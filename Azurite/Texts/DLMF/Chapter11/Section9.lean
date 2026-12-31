/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11Terminant
public import Azurite.Texts.DLMF.Chapter10.Section13
public import Azurite.Texts.DLMF.Chapter11.Section2

@[expose] public section

/-!
# DLMF §11.9(i) Lommel functions: definitions

Formalizations of <https://dlmf.nist.gov/11.9>.

* `a_k(μ, ν)` (`lommelA`, 11.9.4), `s_{μ,ν}` (`lommels`, 11.9.3), `S_{μ,ν}` (`lommelS`, 11.9.5). `LommelReg μ ν`: `μ ± ν ≠ −1, −3, −5, …`.
* 11.9.1: `s_{μ,ν}` and `S_{μ,ν}` are solutions for regular `(μ, ν)` (`dlmf_11_9_1`), and the general solution is 11.9.2 (`dlmf_11_9_2`).
* 11.9.6 without restriction (`dlmf_11_9_6_s`, `dlmf_11_9_6_S`).
* `S_{μ,ν}` is defined for all `μ, ν` by the limit `μ′ → μ`; that the limit exists, also in both variables, is in `Section9Integral.lean`.
* `𝐇_ν` and `𝐊_ν` are the case `μ = ν` (`struveH_eq_lommels`, `struveK_eq_lommelS`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 11.9.4**: `a_k(μ, ν) = ∏_{m=1}^k ((μ + 2m − 1)² − ν²)`. -/
noncomputable def lommelA (μ ν : ℂ) (k : ℕ) : ℂ := ∏ m ∈ Finset.Icc 1 k, ((μ + 2 * m - 1) ^ 2 - ν ^ 2)

/-- `μ ± ν ≠ −1, −3, −5, …`. -/
def LommelReg (μ ν : ℂ) : Prop := ∀ n : ℕ, μ + ν ≠ -(2 * n + 1) ∧ μ - ν ≠ -(2 * n + 1)

/-- **DLMF 11.9.3**: `s_{μ,ν}(z) = z^{μ+1}∑ (−1)^k z^{2k}/a_{k+1}(μ, ν)`. -/
noncomputable def lommels (μ ν z : ℂ) : ℂ := z ^ (μ + 1) * ∑' k : ℕ, (-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1))

/-- The right-hand side of 11.9.5. -/
noncomputable def lommelSF (μ ν z : ℂ) : ℂ :=
  lommels μ ν z + 2 ^ (μ - 1) * Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2) *
    (sin (1 / 2 * (μ - ν) * π) * besselJ ν z - cos (1 / 2 * (μ - ν) * π) * besselY ν z)

open Classical in
/-- **DLMF 11.9.5**: `S_{μ,ν}(z)`; the limiting form if `μ + ν` or `μ − ν` is an odd negative integer. -/
noncomputable def lommelS (μ ν z : ℂ) : ℂ :=
  if LommelReg μ ν then lommelSF μ ν z else limUnder (𝓝[≠] μ) fun μ' => lommelSF μ' ν z

theorem dlmf_11_9_5 {μ ν : ℂ} (h : LommelReg μ ν) (z : ℂ) : lommelS μ ν z = lommels μ ν z +
    2 ^ (μ - 1) * Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2) *
      (sin (1 / 2 * (μ - ν) * π) * besselJ ν z - cos (1 / 2 * (μ - ν) * π) * besselY ν z) := by
  rw [lommelS, ite_eq_left h, lommelSF]

/-! ### The coefficients -/

theorem lommelA_zero (μ ν : ℂ) : lommelA μ ν 0 = 1 := by simp [lommelA]

theorem lommelA_succ (μ ν : ℂ) (k : ℕ) : lommelA μ ν (k + 1) = lommelA μ ν k * ((μ + 2 * k + 1) ^ 2 - ν ^ 2) := by
  rw [lommelA, Finset.prod_Icc_succ_top (by omega), ← lommelA]; congr 2; push_cast; ring

/-- `a_{k+1}(μ, ν) = ((μ+1)² − ν²)a_k(μ + 2, ν)`. -/
theorem lommelA_succ' (μ ν : ℂ) (k : ℕ) : lommelA μ ν (k + 1) = ((μ + 1) ^ 2 - ν ^ 2) * lommelA (μ + 2) ν k := by
  induction k with
  | zero => rw [lommelA_succ, lommelA_zero, lommelA_zero]; simp
  | succ k ih => rw [lommelA_succ, ih, lommelA_succ, mul_assoc]; congr 3; push_cast; ring

/-- **DLMF 11.9.4**, second form: `a_k(μ, ν) = 4^k(½(μ−ν+1))_k(½(μ+ν+1))_k`. -/
theorem dlmf_11_9_4 (μ ν : ℂ) (k : ℕ) :
    lommelA μ ν k = 4 ^ k * (ascPochhammer ℂ k).eval ((μ - ν + 1) / 2) * (ascPochhammer ℂ k).eval ((μ + ν + 1) / 2) := by
  induction k with
  | zero => simp [lommelA_zero]
  | succ k ih => rw [lommelA_succ, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]; ring

theorem lommelA_neg (μ ν : ℂ) (k : ℕ) : lommelA μ (-ν) k = lommelA μ ν k := by simp only [lommelA, neg_sq]

theorem LommelReg.neg {μ ν : ℂ} (h : LommelReg μ ν) : LommelReg μ (-ν) := fun n => by
  rw [← sub_eq_add_neg, sub_neg_eq_add]; exact (h n).symm

theorem lommelReg_neg_iff {μ ν : ℂ} : LommelReg μ (-ν) ↔ LommelReg μ ν := ⟨fun h => by simpa using h.neg, LommelReg.neg⟩

theorem LommelReg.factor_ne {μ ν : ℂ} (h : LommelReg μ ν) (k : ℕ) : (μ + 2 * k + 1) ^ 2 - ν ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (fun e => (h k).1 (by linear_combination e)) (fun e => (h k).2 (by linear_combination e))

theorem LommelReg.add_two {μ ν : ℂ} (h : LommelReg μ ν) : LommelReg (μ + 2) ν := fun n =>
  ⟨fun e => (h (n + 1)).1 (by push_cast; linear_combination e), fun e => (h (n + 1)).2 (by push_cast; linear_combination e)⟩

theorem LommelReg.lommelA_ne_zero {μ ν : ℂ} (h : LommelReg μ ν) (k : ℕ) : lommelA μ ν k ≠ 0 := by
  induction k with
  | zero => simp [lommelA_zero]
  | succ k ih => rw [lommelA_succ]; exact mul_ne_zero ih (h.factor_ne k)

theorem LommelReg.gamma_poles {μ ν : ℂ} (h : LommelReg μ ν) :
    (∀ m : ℕ, 1 / 2 * μ + 1 / 2 * ν + 1 / 2 ≠ -m) ∧ ∀ m : ℕ, 1 / 2 * μ - 1 / 2 * ν + 1 / 2 ≠ -m :=
  ⟨fun m e => (h m).1 (by linear_combination 2 * e), fun m e => (h m).2 (by linear_combination 2 * e)⟩

/-- `s_{μ,ν}(z) = z^{μ+1}∑ c_k(¼z²)^k`, `c_k = (−4)^k/a_{k+1}(μ, ν)`. -/
noncomputable def lommelC (μ ν : ℂ) (k : ℕ) : ℂ := (-4) ^ k / lommelA μ ν (k + 1)

theorem lommelC_term (μ ν z : ℂ) (k : ℕ) : lommelC μ ν k * (1 / 4 * z ^ 2) ^ k = (-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1)) := by
  have e : (-4 : ℂ) ^ k * (1 / 4 * z ^ 2) ^ k = (-1) ^ k * z ^ (2 * k) := by rw [← mul_pow, pow_mul, ← mul_pow]; congr 1; ring
  rw [lommelC, div_mul_eq_mul_div, e, mul_div_assoc]

theorem lommels_eq (μ ν z : ℂ) : lommels μ ν z = z ^ (μ + 1) * qser (lommelC μ ν) z := by
  rw [lommels, qser, pseries]; simp_rw [lommelC_term]

theorem lommelC_entire (μ ν : ℂ) : IsEntireCoeff (lommelC μ ν) := by
  intro R hR
  have hlim : Tendsto (fun k : ℕ => ‖(μ + 2 * k + 3) ^ 2 - ν ^ 2‖) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) - ‖μ‖ - 3) ^ 2 - ‖ν‖ ^ 2) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp ?_)
      simp_rw [sub_sub]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop (⌈‖μ‖⌉₊ + 3)] with k hk
    have hk' : ‖μ‖ + 3 ≤ (k : ℝ) := (add_le_add_left (Nat.le_ceil _) _).trans (by exact_mod_cast hk)
    have h2 : (k : ℝ) - ‖μ‖ - 3 ≤ ‖μ + 2 * k + 3‖ := by
      have h3 : ‖((2 * k + 3 : ℕ) : ℂ)‖ ≤ ‖μ + 2 * k + 3‖ + ‖μ‖ := by
        calc _ = ‖(μ + 2 * k + 3) - μ‖ := by congr 1; push_cast; ring
          _ ≤ _ := norm_sub_le _ _
      rw [Complex.norm_natCast] at h3; push_cast at h3
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc _ ≤ ‖μ + 2 * k + 3‖ ^ 2 - ‖ν‖ ^ 2 := by gcongr; linarith
      _ = ‖(μ + 2 * k + 3) ^ 2‖ - ‖ν ^ 2‖ := by rw [norm_pow, norm_pow]
      _ ≤ _ := norm_sub_norm_le _ _
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually_ge_atTop (8 * R + 1)] with k hk
  have hpos : 0 < ‖(μ + 2 * k + 3) ^ 2 - ν ^ 2‖ := by linarith
  have e : lommelC μ ν (k + 1) = -4 * lommelC μ ν k / ((μ + 2 * k + 3) ^ 2 - ν ^ 2) := by
    rw [lommelC, lommelC, lommelA_succ _ _ (k + 1), pow_succ,
      show μ + 2 * ((k + 1 : ℕ) : ℂ) + 1 = μ + 2 * k + 3 by push_cast; ring]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [e, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), norm_div, norm_mul, pow_succ R, div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h4 : ‖(-4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have h5 : 0 ≤ ‖lommelC μ ν k‖ * R ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hk h5]

theorem lommelC_rec {μ ν : ℂ} (h : LommelReg μ ν) (k : ℕ) :
    ((μ + 1 + 2 * ((k + 1 : ℕ) : ℂ)) ^ 2 - ν ^ 2) * lommelC μ ν (k + 1) = -4 * lommelC μ ν k := by
  have h1 := h.factor_ne (k + 1)
  have h2 := h.lommelA_ne_zero (k + 1)
  rw [lommelC, lommelC, lommelA_succ _ _ (k + 1), show μ + 1 + 2 * ((k + 1 : ℕ) : ℂ) = μ + 2 * ((k + 1 : ℕ) : ℂ) + 1 by ring, pow_succ (-4 : ℂ)]
  field_simp

theorem lommelC_zero {μ ν : ℂ} (h : LommelReg μ ν) : ((μ + 1) ^ 2 - ν ^ 2) * lommelC μ ν 0 = 1 := by
  have h1 := h.factor_ne 0
  rw [Nat.cast_zero, mul_zero, add_zero] at h1
  rw [lommelC, lommelA_succ, lommelA_zero, Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul, mul_one_div_cancel h1]

/-- **DLMF 11.9.3**, with absolute convergence. -/
theorem dlmf_11_9_3 (μ ν z : ℂ) : (Summable fun k : ℕ => ‖(-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1))‖) ∧
    HasSum (fun k : ℕ => z ^ (μ + 1) * ((-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1)))) (lommels μ ν z) := by
  have h1 : Summable fun k : ℕ => ‖(-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1))‖ := by
    simp_rw [← lommelC_term, norm_mul, norm_pow]
    exact lommelC_entire μ ν _ (norm_nonneg _)
  exact ⟨h1, h1.of_norm.hasSum.mul_left _⟩

/-! ### The differential equation -/

theorem IsEntireCoeff.hasSum_mul_index {a : ℕ → ℂ} (ha : IsEntireCoeff a) (u : ℂ) :
    HasSum (fun k : ℕ => (k : ℂ) * a k * u ^ k) (u * pseries (pshift a) u) := by
  have h := (ha.shift.summable u).hasSum.mul_left u
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine h.congr_fun fun k => ?_
  simp only [pshift]; push_cast; ring

theorem lommel_pseries {μ ν : ℂ} (h : LommelReg μ ν) (u : ℂ) :
    ((μ + 1) ^ 2 - ν ^ 2) * pseries (lommelC μ ν) u + 4 * (μ + 2) * (u * pseries (pshift (lommelC μ ν)) u) +
      4 * (u ^ 2 * pseries (pshift (pshift (lommelC μ ν))) u) + 4 * u * pseries (lommelC μ ν) u = 1 := by
  have ha := lommelC_entire μ ν
  have h0 := (ha.summable u).hasSum
  have h1 := ha.hasSum_mul_index u
  have h2 : HasSum (fun k : ℕ => (k : ℂ) * (k - 1) * lommelC μ ν k * u ^ k) (u ^ 2 * pseries (pshift (pshift (lommelC μ ν))) u) := by
    have h3 := (ha.shift.hasSum_mul_index u).mul_left u
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    rw [sq, mul_assoc]
    refine h3.congr_fun fun k => ?_
    simp only [pshift]; push_cast; ring
  have hA : HasSum (fun k : ℕ => ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * lommelC μ ν k * u ^ k)
      (((μ + 1) ^ 2 - ν ^ 2) * pseries (lommelC μ ν) u + 4 * (μ + 2) * (u * pseries (pshift (lommelC μ ν)) u) +
        4 * (u ^ 2 * pseries (pshift (pshift (lommelC μ ν))) u)) :=
    (((h0.mul_left _).add (h1.mul_left (4 * (μ + 2)))).add (h2.mul_left 4)).congr_fun fun k => by ring
  have hB : HasSum (fun k : ℕ => ((μ + 1 + 2 * k) ^ 2 - ν ^ 2) * lommelC μ ν k * u ^ k) (1 - 4 * u * pseries (lommelC μ ν) u) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, lommelC_zero h]
    rw [show 1 - 4 * u * pseries (lommelC μ ν) u - 1 = -(4 * u) * pseries (lommelC μ ν) u by ring]
    refine (h0.mul_left _).congr_fun fun k => ?_
    rw [lommelC_rec h, pow_succ]; ring
  linear_combination hA.unique hB

/-- `s′_{μ,ν}`. -/
noncomputable def lommels1 (μ ν z : ℂ) : ℂ := (μ + 1) * z ^ μ * qser (lommelC μ ν) z + z ^ (μ + 1) * qser1 (lommelC μ ν) z

theorem hasDerivAt_lommels (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : HasDerivAt (lommels μ ν) (lommels1 μ ν z) z := by
  have h := (hasDerivAt_cpow_const' (μ + 1) hz).mul ((lommelC_entire μ ν).hasDerivAt_qser z)
  rw [add_sub_cancel_right] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => lommels_eq μ ν z)

/-- **DLMF 11.9.1** for `s_{μ,ν}`. -/
theorem isInhomSolution_lommels {μ ν : ℂ} (h : LommelReg μ ν) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) (lommels μ ν) := by
  refine isInhomSolution_of_hasDerivAt isOpen_slitPlane (w' := lommels1 μ ν) fun z hz => ⟨hasDerivAt_lommels μ ν hz, ?_⟩
  have hz0 := slitPlane_ne_zero hz
  have ha := lommelC_entire μ ν
  have h1 := (((hasDerivAt_cpow_const' μ hz).const_mul (μ + 1)).mul (ha.hasDerivAt_qser z)).add
    ((hasDerivAt_cpow_const' (μ + 1) hz).mul (ha.hasDerivAt_qser1 z))
  refine h1.congr_deriv ?_
  have h2 := lommel_pseries h (1 / 4 * z ^ 2)
  have p1 : z ^ μ = z ^ (μ - 1) * z := by
    nth_rw 3 [← cpow_one z]; rw [← cpow_add _ _ hz0, sub_add_cancel]
  have p2 : z ^ (μ + 1) = z ^ (μ - 1) * z ^ 2 := by rw [cpow_add _ _ hz0, cpow_one, p1]; ring
  rw [add_sub_cancel_right, lommels_eq, lommels1, p2, p1]
  simp only [qser, qser1, qser2]
  generalize z ^ (μ - 1) = Z
  generalize pseries (lommelC μ ν) (1 / 4 * z ^ 2) = P at *
  generalize pseries (pshift (lommelC μ ν)) (1 / 4 * z ^ 2) = P1 at *
  generalize pseries (pshift (pshift (lommelC μ ν))) (1 / 4 * z ^ 2) = P2 at *
  field_simp
  linear_combination 4 * Z * h2

theorem lommel_bracket_solution (A B ν : ℂ) : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2)
    (fun z => A * besselJ ν z + B * besselY ν z) := (isODESolution_besselJ ν).linearCombo isOpen_slitPlane (isODESolution_besselY ν) A B

/-- **DLMF 11.9.1**: `w″ + w′/z + (1 − ν²/z²)w = z^{μ−1}` for `w = s_{μ,ν}` and `w = S_{μ,ν}`, `μ ± ν ≠ −1, −3, …`, `|ph z| < π`. -/
theorem dlmf_11_9_1 {μ ν : ℂ} (h : LommelReg μ ν) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) (lommels μ ν) ∧
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) (lommelS μ ν) := by
  have h1 := isInhomSolution_lommels h
  refine ⟨h1, ?_⟩
  set c := 2 ^ (μ - 1) * Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2) with hc
  have h2 := h1.add_hom isOpen_slitPlane (lommel_bracket_solution (c * sin (1 / 2 * (μ - ν) * π)) (-(c * cos (1 / 2 * (μ - ν) * π))) ν)
  have e : (fun z => lommels μ ν z + (c * sin (1 / 2 * (μ - ν) * π) * besselJ ν z + -(c * cos (1 / 2 * (μ - ν) * π)) * besselY ν z)) = lommelS μ ν := by
    funext z; rw [dlmf_11_9_5 h, ← hc]; ring
  rwa [e] at h2

theorem isFundamentalPair_besselJ_besselY (ν : ℂ) :
    IsFundamentalPair slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (besselJ ν) (besselY ν) := by
  refine isFundamentalPair_of_wronskian_ne_zero ⟨isOpen_slitPlane, ⟨⟨1, one_mem_slitPlane⟩, isPreconnected_slitPlane⟩, isSimplyConnectedDLMF_slitPlane⟩
    (differentiableOn_const 1 |>.div differentiableOn_id fun z hz => slitPlane_ne_zero hz)
    (((differentiableOn_const (ν ^ 2)).div (differentiableOn_id.pow 2) fun z hz => pow_ne_zero 2 (slitPlane_ne_zero hz)).const_sub 1) (z₀ := 1) one_mem_slitPlane (isODESolution_besselJ ν) (isODESolution_besselY ν) ?_
  rw [(dlmf_10_5_2 ν one_mem_slitPlane).2, mul_one]
  exact div_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)

/-- The general solution of 11.9.1 from one solution. -/
theorem lommel_general {r w₀ : ℂ → ℂ} {ν : ℂ} (h : IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) r w₀) (w : ℂ → ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) r w ↔
      ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = w₀ z + A * besselJ ν z + B * besselY ν z := by
  constructor
  · exact fun hw => dlmf_1_13_9 isOpen_slitPlane (isFundamentalPair_besselJ_besselY ν) h hw
  · rintro ⟨A, B, hw⟩
    have h1 := dlmf_1_13_9_converse isOpen_slitPlane (isODESolution_besselJ ν) (isODESolution_besselY ν) h A B
    refine isInhomSolution_of_hasDerivAt isOpen_slitPlane (w' := deriv fun z => w₀ z + A * besselJ ν z + B * besselY ν z) fun z hz => ?_
    obtain ⟨d1, d2⟩ := h1.hasDerivAt isOpen_slitPlane hz
    refine ⟨d1.congr_of_eventuallyEq ?_, by rw [hw z hz]; exact d2⟩
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy using hw y hy

/-- **DLMF 11.9.2**: for `μ ± ν ≠ −1, −3, …` the solutions of 11.9.1 on `|ph z| < π` are the functions `s_{μ,ν} + AJ_ν + BY_ν`. -/
theorem dlmf_11_9_2 {μ ν : ℂ} (h : LommelReg μ ν) (w : ℂ → ℂ) :
    IsInhomSolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (fun z => z ^ (μ - 1)) w ↔
      ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = lommels μ ν z + A * besselJ ν z + B * besselY ν z :=
  lommel_general (isInhomSolution_lommels h) w

/-! ### Reflection formulas -/

/-- **DLMF 11.9.6**: `s_{μ,−ν} = s_{μ,ν}`. -/
theorem dlmf_11_9_6_s (μ ν z : ℂ) : lommels μ (-ν) z = lommels μ ν z := by simp only [lommels, lommelA_neg]

/-- `sin(½(μ−ν)π)J_ν − cos(½(μ−ν)π)Y_ν = (cos(½(μ−ν)π)J_{−ν} − cos(½(μ+ν)π)J_ν)/sin(νπ)`, `ν ∉ ℤ`. -/
theorem lommel_bracket_eq {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (μ z : ℂ) :
    sin (1 / 2 * (μ - ν) * π) * besselJ ν z - cos (1 / 2 * (μ - ν) * π) * besselY ν z =
      (cos (1 / 2 * (μ - ν) * π) * besselJ (-ν) z - cos (1 / 2 * (μ + ν) * π) * besselJ ν z) / sin (ν * π) := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have e : cos (1 / 2 * (μ + ν) * π) = cos (1 / 2 * (μ - ν) * π) * cos (ν * π) - sin (1 / 2 * (μ - ν) * π) * sin (ν * π) := by
    rw [← cos_add]; congr 1; ring
  rw [dlmf_10_2_3 hν, e]
  field_simp; ring

theorem lommelSF_neg (μ ν z : ℂ) : lommelSF μ (-ν) z = lommelSF μ ν z := by
  have key : sin (1 / 2 * (μ - -ν) * π) * besselJ (-ν) z - cos (1 / 2 * (μ - -ν) * π) * besselY (-ν) z =
      sin (1 / 2 * (μ - ν) * π) * besselJ ν z - cos (1 / 2 * (μ - ν) * π) * besselY ν z := by
    by_cases hν : ∃ n : ℤ, ν = n
    · obtain ⟨n, rfl⟩ := hν
      rw [dlmf_10_4_1_J, dlmf_10_4_1_Y, show 1 / 2 * (μ - -(n : ℂ)) * π = 1 / 2 * (μ - n) * π + n * π by ring, sin_add, cos_add, cos_int_mul_pi_complex,
        sin_int_mul_pi_complex]
      have h1 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; simp
      linear_combination (sin (1 / 2 * (μ - n) * π) * besselJ n z - cos (1 / 2 * (μ - n) * π) * besselY n z) * h1
    · push Not at hν
      have hν' : ∀ n : ℤ, -ν ≠ n := fun n e => hν (-n) (by push_cast; linear_combination -e)
      rw [lommel_bracket_eq hν, lommel_bracket_eq hν', neg_neg, neg_mul, sin_neg, sub_neg_eq_add, ← sub_eq_add_neg, div_neg, ← neg_div]
      congr 1; ring
  rw [lommelSF, lommelSF, dlmf_11_9_6_s, key, show 1 / 2 * μ + 1 / 2 * -ν + 1 / 2 = 1 / 2 * μ - 1 / 2 * ν + 1 / 2 by ring,
    show 1 / 2 * μ - 1 / 2 * -ν + 1 / 2 = 1 / 2 * μ + 1 / 2 * ν + 1 / 2 by ring]
  ring

/-- **DLMF 11.9.6**: `S_{μ,−ν} = S_{μ,ν}`. -/
theorem dlmf_11_9_6_S (μ ν z : ℂ) : lommelS μ (-ν) z = lommelS μ ν z := by
  simp only [lommelS, lommelSF_neg]
  by_cases h : LommelReg μ ν
  · rw [ite_eq_left h, ite_eq_left h.neg]
  · rw [ite_eq_right h, ite_eq_right (mt lommelReg_neg_iff.1 h)]

/-! ### Recurrence in `μ` -/

theorem lommels_add_two {μ ν : ℂ} (h : LommelReg μ ν) {z : ℂ} (hz : z ≠ 0) :
    lommels (μ + 2) ν z = z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommels μ ν z := by
  have h0 := h.factor_ne 0
  rw [Nat.cast_zero, mul_zero, add_zero] at h0
  have h1 := (dlmf_11_9_3 μ ν z).2.mul_left ((μ + 1) ^ 2 - ν ^ 2)
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, one_mul, lommelA_succ, lommelA_zero, Nat.cast_zero, add_zero] at h2
  rw [show ((μ + 1) ^ 2 - ν ^ 2) * (z ^ (μ + 1) * (1 / ((μ + 1) ^ 2 - ν ^ 2))) = z ^ (μ + 1) by field_simp] at h2
  have h3 := (dlmf_11_9_3 (μ + 2) ν z).2.neg
  have h4 := h3.unique (h2.congr_fun fun k => by
    have e1 : z ^ (μ + 2 + 1) = z ^ (μ + 1) * z ^ 2 := by rw [show μ + 2 + 1 = μ + 1 + 2 by ring, cpow_add _ _ hz, cpow_ofNat]
    rw [← lommelA_succ, ← lommelA_succ, lommelA_succ' μ ν (k + 1), e1, pow_succ (-1 : ℂ) k, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (z ^ (μ + 1) * z ^ 2 * (-1) ^ k * z ^ (2 * k) * (lommelA (μ + 2) ν (k + 1))⁻¹) * mul_inv_cancel₀ h0)
  linear_combination -h4

theorem lommelSF_add_two {μ ν : ℂ} (h : LommelReg μ ν) {z : ℂ} (hz : z ≠ 0) :
    lommelSF (μ + 2) ν z = z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelSF μ ν z := by
  obtain ⟨g1, g2⟩ := h.gamma_poles
  have e1 := Complex.Gamma_add_one _ (by have := g1 0; rwa [Nat.cast_zero, neg_zero] at this)
  have e2 := Complex.Gamma_add_one _ (by have := g2 0; rwa [Nat.cast_zero, neg_zero] at this)
  have e3 : (2 : ℂ) ^ (μ + 2 - 1) = 2 ^ (μ - 1) * 4 := by
    rw [show μ + 2 - 1 = μ - 1 + 2 by ring, cpow_add _ _ two_ne_zero, cpow_ofNat]; norm_num
  rw [lommelSF, lommelSF, lommels_add_two h hz, show 1 / 2 * (μ + 2) + 1 / 2 * ν + 1 / 2 = 1 / 2 * μ + 1 / 2 * ν + 1 / 2 + 1 by ring,
    show 1 / 2 * (μ + 2) - 1 / 2 * ν + 1 / 2 = 1 / 2 * μ - 1 / 2 * ν + 1 / 2 + 1 by ring, e1, e2, e3,
    show 1 / 2 * (μ + 2 - ν) * (π : ℂ) = 1 / 2 * (μ - ν) * π + π by ring, sin_add_pi, cos_add_pi]
  ring

/-! ### Struve functions -/

theorem lommelC_gamma {μ ν : ℂ} (h : LommelReg μ ν) (k : ℕ) : lommelC μ ν k =
    1 / 4 * (Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2)) *
      ((-1) ^ k * ((Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2 + (k + 1 : ℕ)))⁻¹ * (Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2 + (k + 1 : ℕ)))⁻¹)) := by
  obtain ⟨g1, g2⟩ := h.gamma_poles
  rw [lommelC, dlmf_11_9_4, show (μ - ν + 1) / 2 = 1 / 2 * μ - 1 / 2 * ν + 1 / 2 by ring, show (μ + ν + 1) / 2 = 1 / 2 * μ + 1 / 2 * ν + 1 / 2 by ring,
    ascPochhammer_eval_eq_Gamma g1, ascPochhammer_eval_eq_Gamma g2, neg_pow, pow_succ (4 : ℂ)]
  have h4 : (4 : ℂ) ^ k ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem lommelReg_self {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) : LommelReg ν ν := fun n =>
  ⟨fun e => hν n (by linear_combination 1 / 2 * e), fun e => by
    rw [sub_self] at e
    have h := congrArg re e
    simp at h
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- `𝐇_ν = 2^{1−ν}/(√πΓ(ν+½))·s_{ν,ν}`: 11.2.7 is the case `μ = ν` of 11.9.1. -/
theorem struveH_eq_lommels {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) (z : ℂ) :
    struveH ν z = 2 ^ (1 - ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * lommels ν ν z := by
  have hG := Complex.Gamma_ne_zero hν
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hh : Gamma (1 / 2 : ℂ) = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  have hC : ∀ k, lommelC ν ν k = 1 / 4 * (Gamma (ν + 1 / 2) * √π) * struveC ν k := fun k => by
    rw [lommelC_gamma (lommelReg_self hν), show 1 / 2 * ν + 1 / 2 * ν + 1 / 2 = ν + 1 / 2 by ring, show 1 / 2 * ν - 1 / 2 * ν + 1 / 2 = 1 / 2 by ring, hh,
      struveC, show ν + 1 / 2 + ((k + 1 : ℕ) : ℂ) = ν + k + 3 / 2 by push_cast; ring, show 1 / 2 + ((k + 1 : ℕ) : ℂ) = k + 3 / 2 by push_cast; ring]
    ring
  have e1 : (1 / 2 * z) ^ (ν + 1) = 2 ^ (1 - ν) * (1 / 4) * z ^ (ν + 1) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_pos_mul_cpow (by norm_num), show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), ← cpow_neg,
      show -(ν + 1) = 1 - ν - 2 by ring, cpow_sub _ _ two_ne_zero, cpow_ofNat]
    ring
  have e2 : qser (lommelC ν ν) z = 1 / 4 * (Gamma (ν + 1 / 2) * √π) * qser (struveC ν) z := by
    rw [qser, qser, pseries, pseries, ← tsum_mul_left]
    exact tsum_congr fun k => by rw [hC]; ring
  rw [struveH_eq, lommels_eq, e1, e2]
  generalize Gamma (ν + 1 / 2) = G at *
  field_simp

/-- `𝐊_ν = 2^{1−ν}/(√πΓ(ν+½))·S_{ν,ν}`. -/
theorem struveK_eq_lommelS {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -n) (z : ℂ) :
    struveK ν z = 2 ^ (1 - ν) / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * lommelS ν ν z := by
  have hG := Complex.Gamma_ne_zero hν
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hh : Gamma (1 / 2 : ℂ) = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  have h2 : (2 : ℂ) ^ (1 - ν) * 2 ^ (ν - 1) = 1 := by rw [← cpow_add _ _ two_ne_zero, show 1 - ν + (ν - 1) = 0 by ring, cpow_zero]
  rw [struveK, struveH_eq_lommels hν, dlmf_11_9_5 (lommelReg_self hν), show 1 / 2 * ν + 1 / 2 * ν + 1 / 2 = ν + 1 / 2 by ring,
    show 1 / 2 * ν - 1 / 2 * ν + 1 / 2 = 1 / 2 by ring, hh, sub_self, mul_zero, zero_mul, sin_zero, cos_zero]
  generalize (2 : ℂ) ^ (1 - ν) = X at *
  generalize (2 : ℂ) ^ (ν - 1) = Y at *
  generalize Gamma (ν + 1 / 2) = G at *
  field_simp
  linear_combination (besselY ν z * √π * G) * h2

end Azurite.DLMF
