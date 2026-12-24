/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2
public import Azurite.Texts.DLMF.Chapter1.Section13
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-!
# DLMF §10.2(i)–(ii): Bessel's equation and `J_ν`

`J_ν(z) = (½z)^ν ∑ (−1)^k (¼z²)^k / (k! Γ(ν+k+1))` (10.2.2, `besselJ`) with the principal
`(½z)^ν`; `1/Γ` vanishes at the poles of `Γ` (Mathlib's `Γ(−n) = 0`), which is how the series is
read when `ν + k + 1` is a nonpositive integer. It is Mathlib's `Complex.besselJ`
(`besselJ_eq_complexBesselJ`).

`J_ν(z) = (½z)^ν E_ν(z)` with the entire function `E_ν(z) = ∑ c_k(ν) (¼z²)^k` (`besselE`,
`c_k(ν) = (−1)^k/(k! Γ(ν+k+1))`, `besselC`), and the coefficients obey
`k(ν+k) c_k(ν) = −c_{k−1}(ν)` for every `ν` (`besselC_rec`, from `1/Γ(s) = s/Γ(s+1)`). Everything
below is termwise differentiation of `E` (`hasDerivAt_tsum_of_eventually_le`), with the uniform
bound `|1/Γ(μ+k+1)| ≤ B` for `|μ| ≤ R`, `k ≥ ⌈R⌉` (`exists_norm_inv_Gamma_le`).

* **10.2.1** for `J_ν` (`dlmf_10_2_1_besselJ`, `isODESolution_besselJ`).
* **10.2.2** (`besselJ`, `dlmf_10_2_2`); analytic in the cut plane (`dlmf_10_2_2_analytic`), entire
  for integer order (`dlmf_10_2_2_entire_int`), each branch entire in `ν` for fixed `z ≠ 0`
  (`dlmf_10_2_2_entire_nu`, `dlmf_10_2_2_entire_nu_branch`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `1/Γ` -/

/-- `1/Γ(s) = s/Γ(s+1)` for every `s`, including the poles (both sides vanish there). -/
theorem inv_Gamma_eq_mul_inv_Gamma_add_one (s : ℂ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · subst hs; simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one s hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- `|1/Γ(μ+k+1)|` is bounded uniformly for `|μ| ≤ R` and `k ≥ ⌈R⌉`. -/
theorem exists_norm_inv_Gamma_le (R : ℝ) :
    ∃ B : ℝ, ∀ μ : ℂ, ‖μ‖ ≤ R → ∀ k : ℕ, ⌈R⌉₊ ≤ k → ‖(Gamma (μ + k + 1))⁻¹‖ ≤ B := by
  set N := ⌈R⌉₊
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (f := fun μ => (Gamma (μ + N + 1))⁻¹)
    ((differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const (N : ℂ)).add_const 1)).continuous
      |>.continuousOn |>.congr fun μ _ => rfl)
  refine ⟨B, fun μ hμ k hk => ?_⟩
  have hμB : ‖(Gamma (μ + N + 1))⁻¹‖ ≤ B := hB μ (by simpa using hμ)
  induction k, hk using Nat.le_induction with
  | base => exact hμB
  | succ k hk ih =>
    have hre : 1 ≤ (μ + k + 1).re := by
      have h1 : -R ≤ μ.re := by
        have := abs_re_le_norm μ
        rw [abs_le] at this; linarith
      have h2 : R ≤ (k : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hk)
      simp; linarith
    have hne : μ + k + 1 ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
    have hn : 1 ≤ ‖μ + k + 1‖ := hre.trans (re_le_norm _)
    have e : μ + ((k + 1 : ℕ) : ℂ) + 1 = (μ + k + 1) + 1 := by push_cast; ring
    rw [e, Complex.Gamma_add_one _ hne, mul_inv, norm_mul, norm_inv]
    calc ‖μ + k + 1‖⁻¹ * ‖(Gamma (μ + k + 1))⁻¹‖ ≤ 1 * ‖(Gamma (μ + k + 1))⁻¹‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn) (norm_nonneg _)
      _ ≤ B := by rw [one_mul]; exact ih

/-! ### Termwise differentiation with an eventual bound -/

/-- A series of entire functions that is bounded, on every disc and from some index on, by a
summable sequence, is differentiable term by term. -/
theorem hasDerivAt_tsum_of_eventually_le {F F' : ℕ → ℂ → ℂ}
    (hF : ∀ k w, HasDerivAt (F k) (F' k w) w)
    (hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∃ N, ∀ k, N ≤ k → ∀ w, ‖w‖ ≤ R → ‖F k w‖ ≤ u k)
    (z : ℂ) :
    Summable (fun k => F' k z) ∧ HasDerivAt (fun w => ∑' k, F k w) (∑' k, F' k z) z := by
  choose u hu N hN using hb
  have hC : ∀ R k, ∃ C, ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖F k w‖ ≤ C := fun R k =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (fun w _ => (hF k w).continuousAt.continuousWithinAt)
  choose C hC using hC
  refine hasDerivAt_tsum_of_norm_le hF (u := fun R k => if N R ≤ k then u R k else C R k)
    (fun R => ?_) (fun R k w hw => ?_) z
  · rw [← summable_nat_add_iff (N R)]
    have := (summable_nat_add_iff (N R)).2 (hu R)
    refine this.congr fun n => ?_
    simp
  · split_ifs with h
    · exact hN R k h w hw
    · exact hC R k w (by simpa using hw)

/-! ### The coefficients and `E_ν` -/

/-- `c_k(ν) = (−1)^k/(k! Γ(ν+k+1))`. -/
noncomputable def besselC (ν : ℂ) (k : ℕ) : ℂ := (-1) ^ k / (k ! * Gamma (ν + k + 1))

/-- `k(ν+k) c_k(ν) = −c_{k−1}(ν)`. -/
theorem besselC_rec (ν : ℂ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * (ν + (k + 1 : ℕ)) * besselC ν (k + 1) = -besselC ν k := by
  unfold besselC
  have h := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + k + 1)
  have e : ν + ((k + 1 : ℕ) : ℂ) + 1 = ν + k + 1 + 1 := by push_cast; ring
  rw [e, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, h, Nat.factorial_succ]
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  field_simp
  ring

theorem norm_besselC_le (ν : ℂ) (k : ℕ) :
    ‖besselC ν k‖ = ‖(Gamma (ν + k + 1))⁻¹‖ / k ! := by
  unfold besselC
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_inv]
  simp [div_eq_mul_inv, mul_comm]

/-- `E_ν(z) = ∑ c_k(ν) (¼z²)^k`, entire in `z` (and in `ν`). -/
noncomputable def besselE (ν z : ℂ) : ℂ := ∑' k, besselC ν k * (1 / 4 * z ^ 2) ^ k

/-! ### `J_ν` -/

/-- **DLMF 10.2.2**: the Bessel function of the first kind,
`J_ν(z) = (½z)^ν ∑ (−1)^k (¼z²)^k / (k! Γ(ν+k+1))` (principal branch of `(½z)^ν`). -/
noncomputable def besselJ (ν z : ℂ) : ℂ :=
  (1 / 2 * z) ^ ν * ∑' k : ℕ, (-1) ^ k * (1 / 4 * z ^ 2) ^ k / (k ! * Gamma (ν + k + 1))

theorem besselJ_eq_mul_besselE (ν z : ℂ) : besselJ ν z = (1 / 2 * z) ^ ν * besselE ν z := by
  unfold besselJ besselE besselC
  congr 1
  exact tsum_congr fun k => by ring

/-- `J_ν` is Mathlib's `Complex.besselJ`. -/
theorem besselJ_eq_complexBesselJ (ν z : ℂ) : besselJ ν z = Complex.besselJ ν z := by
  rw [besselJ, Complex.besselJ, regularizedHGFun, regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  congr 1
  · ring_nf
  · refine tsum_congr fun k => ?_
    simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul]
    have e : ν + 1 + (k : ℂ) = ν + k + 1 := by ring
    rw [e, show -(z / 2) ^ 2 = -1 * (1 / 4 * z ^ 2) by ring, mul_pow]
    simp only [mul_pow]; ring


/-! ### Entire power series -/

/-- `∑ aₖ uᵏ` converges absolutely for every `u`. -/
def IsEntireCoeff (a : ℕ → ℂ) : Prop := ∀ R : ℝ, 0 ≤ R → Summable fun k => ‖a k‖ * R ^ k

/-- `∑ aₖ uᵏ`. -/
noncomputable def pseries (a : ℕ → ℂ) (u : ℂ) : ℂ := ∑' k, a k * u ^ k

/-- The coefficients `(k+1) a_{k+1}` of the derivative. -/
noncomputable def pshift (a : ℕ → ℂ) (k : ℕ) : ℂ := ((k : ℂ) + 1) * a (k + 1)

variable {a : ℕ → ℂ}

theorem IsEntireCoeff.summable (ha : IsEntireCoeff a) (u : ℂ) : Summable fun k => a k * u ^ k :=
  Summable.of_norm (by simpa [norm_mul, norm_pow] using ha ‖u‖ (norm_nonneg u))

theorem IsEntireCoeff.shift (ha : IsEntireCoeff a) : IsEntireCoeff (pshift a) := by
  intro R hR
  set R' := max R 1 with hR'
  have hR1 : 1 ≤ R' := le_max_right _ _
  have hR0 : 0 < R' := by linarith
  have h2 := ((summable_nat_add_iff 1).2 (ha (2 * R') (by positivity))).div_const R'
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
  have hk : (k : ℝ) + 1 ≤ 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k + 1)
    exact_mod_cast this.le
  have hRk : R ^ k ≤ R' ^ k := pow_le_pow_left₀ hR (le_max_left _ _) k
  have hn : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  simp only [pshift, norm_mul, hn]
  rw [mul_pow, pow_succ R', le_div_iff₀ hR0]
  have ha0 := norm_nonneg (a (k + 1))
  calc ((k : ℝ) + 1) * ‖a (k + 1)‖ * R ^ k * R'
      ≤ 2 ^ (k + 1) * ‖a (k + 1)‖ * R' ^ k * R' := by gcongr
    _ = ‖a (k + 1)‖ * (2 ^ (k + 1) * (R' ^ k * R')) := by ring

theorem IsEntireCoeff.hasDerivAt (ha : IsEntireCoeff a) (u : ℂ) :
    HasDerivAt (pseries a) (pseries (pshift a) u) u := by
  obtain ⟨hs, hd⟩ := hasDerivAt_tsum_of_norm_le (F := fun k w => a k * w ^ k)
    (F' := fun k w => a k * ((k : ℂ) * w ^ (k - 1)))
    (fun k w => (hasDerivAt_pow k w).const_mul (a k))
    (u := fun R k => ‖a k‖ * |R| ^ k) (fun R => ha |R| (abs_nonneg R))
    (fun R k w hw => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hw.trans (le_abs_self R)) k) (norm_nonneg _)) u
  have e : ∑' k, a k * ((k : ℂ) * u ^ (k - 1)) = pseries (pshift a) u := by
    rw [hs.tsum_eq_zero_add, pseries]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, pshift, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    exact tsum_congr fun k => by ring
  rw [← e]
  exact hd

/-! ### The series of `E_ν` and its equation -/

theorem besselC_entire (ν : ℂ) : IsEntireCoeff (besselC ν) := by
  intro R hR
  obtain ⟨B, hB⟩ := exists_norm_inv_Gamma_le ‖ν‖
  refine Summable.of_norm_bounded_eventually_nat ((Real.summable_pow_div_factorial R).mul_left B) ?_
  filter_upwards [eventually_ge_atTop ⌈‖ν‖⌉₊] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_besselC_le]
  have := hB ν le_rfl k hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- The equation `u G″ + (ν+1) G′ + G = 0` of `G(u) = ∑ c_k(ν) uᵏ` (so `E_ν(z) = G(¼z²)`). -/
theorem besselG_ode (ν u : ℂ) :
    u * pseries (pshift (pshift (besselC ν))) u + (ν + 1) * pseries (pshift (besselC ν)) u +
      pseries (besselC ν) u = 0 := by
  have ha := besselC_entire ν
  have h0 := ha.summable u
  have h1 := ha.shift.summable u
  have h2 := ha.shift.shift.summable u
  have key : ∀ k : ℕ, (k : ℂ) * ((k : ℂ) + 1) * (besselC ν) (k + 1) * u ^ k =
      -((besselC ν) k * u ^ k) - (ν + 1) * (pshift (besselC ν) k * u ^ k) := by
    intro k
    have hr := besselC_rec ν k
    simp only [pshift]
    push_cast at hr
    linear_combination (u ^ k) * hr
  have h3 : Summable fun k : ℕ => (k : ℂ) * ((k : ℂ) + 1) * (besselC ν) (k + 1) * u ^ k := by
    simp_rw [key]; exact h0.neg.sub (h1.mul_left _)
  have hT : ∑' k : ℕ, (k : ℂ) * ((k : ℂ) + 1) * (besselC ν) (k + 1) * u ^ k =
      u * pseries (pshift (pshift (besselC ν))) u := by
    rw [h3.tsum_eq_zero_add, pseries, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add, pshift, Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun k => by ring
  have hS : pseries (besselC ν) u =
      -(∑' k : ℕ, (k : ℂ) * ((k : ℂ) + 1) * (besselC ν) (k + 1) * u ^ k) -
      (ν + 1) * pseries (pshift (besselC ν)) u := by
    simp_rw [key]
    rw [pseries, pseries, h0.neg.tsum_sub (h1.mul_left _), tsum_neg, tsum_mul_left]
    ring
  rw [hS, hT]; ring

/-! ### Functions of `¼z²` -/

/-- `F(¼z²)` for `F(u) = ∑ aₖ uᵏ`. -/
noncomputable def qser (a : ℕ → ℂ) (z : ℂ) : ℂ := pseries a (1 / 4 * z ^ 2)

/-- `d/dz F(¼z²) = F′(¼z²) · ½z`. -/
noncomputable def qser1 (a : ℕ → ℂ) (z : ℂ) : ℂ := pseries (pshift a) (1 / 4 * z ^ 2) * (1 / 2 * z)

/-- `d²/dz² F(¼z²) = F″(¼z²) (½z)² + ½ F′(¼z²)`. -/
noncomputable def qser2 (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  pseries (pshift (pshift a)) (1 / 4 * z ^ 2) * (1 / 2 * z) ^ 2 +
    pseries (pshift a) (1 / 4 * z ^ 2) * (1 / 2)

theorem hasDerivAt_quarter_sq (z : ℂ) : HasDerivAt (fun z : ℂ => 1 / 4 * z ^ 2) (1 / 2 * z) z := by
  have := (hasDerivAt_pow 2 z).const_mul (1 / 4 : ℂ)
  convert this using 1; push_cast; ring

theorem IsEntireCoeff.hasDerivAt_qser (ha : IsEntireCoeff a) (z : ℂ) :
    HasDerivAt (qser a) (qser1 a z) z :=
  (ha.hasDerivAt _).comp z (hasDerivAt_quarter_sq z)

theorem IsEntireCoeff.hasDerivAt_qser1 (ha : IsEntireCoeff a) (z : ℂ) :
    HasDerivAt (qser1 a) (qser2 a z) z := by
  have h1 := ((ha.shift.hasDerivAt _).comp z (hasDerivAt_quarter_sq z)).mul
    ((hasDerivAt_id z).const_mul (1 / 2 : ℂ))
  have e : qser1 a = fun w =>
      (pseries (pshift a) ∘ fun z : ℂ => 1 / 4 * z ^ 2) w * (1 / 2 * id w) := rfl
  rw [e]
  exact h1.congr_deriv (by simp only [qser2, id, Function.comp]; ring)

theorem besselE_eq_qser (ν : ℂ) : besselE ν = qser (besselC ν) := rfl

/-! ### Derivatives of `J_ν` -/

theorem half_mul_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : 1 / 2 * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [mul_re, mul_im, one_div, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
  rcases hz with h | h
  · left; norm_num; linarith
  · right; norm_num; exact h

/-- `d/dz (½z)^ν = ν (½z)^{ν−1} · ½`. -/
theorem hasDerivAt_half_cpow (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => (1 / 2 * w) ^ ν) (ν * (1 / 2 * w) ^ (ν - 1) * (1 / 2)) w :=
  ((hasDerivAt_id w).const_mul (1 / 2 : ℂ)).cpow_const (by simpa using half_mul_mem_slitPlane hw)
    |>.congr_deriv (by simp)

/-- `J_ν′`. -/
noncomputable def besselJ1 (ν w : ℂ) : ℂ :=
  ν * (1 / 2 * w) ^ (ν - 1) * (1 / 2) * besselE ν w + (1 / 2 * w) ^ ν * qser1 (besselC ν) w

/-- `J_ν″`. -/
noncomputable def besselJ2 (ν w : ℂ) : ℂ :=
  ν * ((ν - 1) * (1 / 2 * w) ^ (ν - 1 - 1) * (1 / 2)) * (1 / 2) * besselE ν w +
    2 * (ν * (1 / 2 * w) ^ (ν - 1) * (1 / 2)) * qser1 (besselC ν) w +
    (1 / 2 * w) ^ ν * qser2 (besselC ν) w

theorem besselJ_eq_fun (ν : ℂ) : besselJ ν = fun w => (1 / 2 * w) ^ ν * besselE ν w :=
  funext (besselJ_eq_mul_besselE ν)

theorem hasDerivAt_besselJ (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (besselJ ν) (besselJ1 ν w) w := by
  rw [besselJ_eq_fun]
  exact (hasDerivAt_half_cpow ν hw).mul ((besselC_entire ν).hasDerivAt_qser w)

theorem hasDerivAt_besselJ1 (ν : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (besselJ1 ν) (besselJ2 ν w) w := by
  have hP1 : HasDerivAt (fun w : ℂ => ν * (1 / 2 * w) ^ (ν - 1) * (1 / 2))
      (ν * ((ν - 1) * (1 / 2 * w) ^ (ν - 1 - 1) * (1 / 2)) * (1 / 2)) w :=
    ((hasDerivAt_half_cpow (ν - 1) hw).const_mul ν).mul_const (1 / 2 : ℂ)
  have := (hP1.mul ((besselC_entire ν).hasDerivAt_qser w)).add
    ((hasDerivAt_half_cpow ν hw).mul ((besselC_entire ν).hasDerivAt_qser1 w))
  exact this.congr_deriv (by simp only [besselJ2, besselE_eq_qser]; ring)

theorem deriv_besselJ_eventuallyEq (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) =ᶠ[𝓝 z] besselJ1 ν :=
  Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun _ hw =>
    (hasDerivAt_besselJ ν hw).deriv

theorem deriv_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) z = besselJ1 ν z := (hasDerivAt_besselJ ν hz).deriv

theorem deriv_deriv_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv (besselJ ν)) z = besselJ2 ν z := by
  rw [(deriv_besselJ_eventuallyEq ν hz).deriv_eq, (hasDerivAt_besselJ1 ν hz).deriv]

/-- The algebra behind 10.2.1: with `q = ½z ≠ 0`, `(q^{ν−1}, q^{ν−2}) = (q^ν/q, q^ν/q²)`. -/
theorem half_cpow_sub_one {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    (1 / 2 * z) ^ (ν - 1) = (1 / 2 * z) ^ ν / (1 / 2 * z) := by
  rw [cpow_sub _ _ (mul_ne_zero (by norm_num) hz), cpow_one]

theorem half_cpow_sub_two {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    (1 / 2 * z) ^ (ν - 1 - 1) = (1 / 2 * z) ^ ν / (1 / 2 * z) ^ 2 := by
  rw [half_cpow_sub_one hz, half_cpow_sub_one hz]; ring

/-- **DLMF 10.2.1** for `J_ν`: `z² J″ + z J′ + (z² − ν²) J = 0` in the cut plane. -/
theorem dlmf_10_2_1_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselJ ν)) z + z * deriv (besselJ ν) z +
      (z ^ 2 - ν ^ 2) * besselJ ν z = 0 := by
  rw [deriv_deriv_besselJ ν hz, deriv_besselJ ν hz, besselJ_eq_mul_besselE]
  have hG := besselG_ode ν (1 / 4 * z ^ 2)
  have hz0 := slitPlane_ne_zero hz
  simp only [besselJ1, besselJ2, qser1, qser2, half_cpow_sub_one hz0]
  rw [show besselE ν z = pseries (besselC ν) (1 / 4 * z ^ 2) from rfl]
  generalize (1 / 2 * z) ^ ν = p
  generalize pseries (besselC ν) (1 / 4 * z ^ 2) = G0 at hG ⊢
  generalize pseries (pshift (besselC ν)) (1 / 4 * z ^ 2) = G1 at hG ⊢
  generalize pseries (pshift (pshift (besselC ν))) (1 / 4 * z ^ 2) = G2 at hG ⊢
  field_simp
  linear_combination (4 * p * z ^ 2) * hG

/-- `J_ν` solves 10.2.1 in the form `w″ + (1/z) w′ + (1 − ν²/z²) w = 0` on the cut plane. -/
theorem isODESolution_besselJ (ν : ℂ) :
    IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) (besselJ ν) := by
  refine ⟨fun w hw => (hasDerivAt_besselJ ν hw).differentiableAt.differentiableWithinAt,
    fun z hz => ?_⟩
  have h := dlmf_10_2_1_besselJ ν hz
  have hz0 := slitPlane_ne_zero hz
  field_simp
  linear_combination h

/-! ### Analyticity in `z` -/

/-- **DLMF §10.2(ii)**: the principal branch of `J_ν` is analytic in the plane cut along
`(−∞, 0]`. -/
theorem dlmf_10_2_2_analytic (ν : ℂ) : AnalyticOnNhd ℂ (besselJ ν) slitPlane :=
  (isODESolution_besselJ ν).analyticOnNhd isOpen_slitPlane

/-- **DLMF §10.2(ii)**: `J_n` is entire for `n ∈ ℤ`. -/
theorem dlmf_10_2_2_entire_int (n : ℤ) : Differentiable ℂ (besselJ n) := by
  intro z
  rw [show besselJ (n : ℂ) = Complex.besselJ n from funext (besselJ_eq_complexBesselJ n)]
  exact (Complex.analyticAt_besselJ_int n z).differentiableAt

end Azurite.DLMF
