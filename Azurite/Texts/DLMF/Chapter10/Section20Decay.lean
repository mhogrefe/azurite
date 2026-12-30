/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Liouville
public import Azurite.Texts.DLMF.Chapter10.Section20Weight

@[expose] public section

/-!
# Decay of `ψ` and `ψA_k − A_k″` as `ζ → ±∞` (DLMF §10.20)

Both are `O(|ζ|^{−2})` at `±∞`. As `ζ → −∞`, `|p| = (z² − 1)^{−1/2} ≤ (3/2)|ζ|^{−3/2}` (from 10.20.3), and
a polynomial of weight `K` (`UfWt (−3) K`) is `O(|ζ|^{K/2})` (`norm_aeval_le_of_wt`). As `ζ → +∞`,
`z ≤ 2e^{−(2/3)ζ^{3/2}}` (from 10.20.2), so `p − 1` is super-exponentially small, and a polynomial is
its `p = 1` projection up to `O(ζ^{−2})`. Hence `|ψ|·|ζ|^{−1/2}` and `|ψA_k − A_k″|·|ζ|^{−1/2}` are
integrable on `ℝ` (`integrable_unifPsiL`, `integrable_unifG`): the variations
`𝒱(|ζ|^{1/2}B₀)` and `𝒱(|ζ|^{1/2}B_k)` of §2.8(iii) are finite.
-/

open Filter Topology Set MeasureTheory MvPolynomial Complex
open scoped ContDiff Real

namespace Azurite.DLMF

/-! ### `z(ζ)` at `±∞` -/

theorem unifZOf_le_exp {ζ : ℝ} (hζ : 0 < ζ) :
    unifZOf ζ ≤ 2 * Real.exp (-(2 / 3 * ζ ^ (3 / 2 : ℝ))) := by
  have hz := unifZOf_pos ζ
  have hz1 := (unifZOf_lt_one hζ).le
  obtain ⟨h1, h2⟩ := dlmf_10_20_2 hz hz1
  rw [unifZeta_unifZOf] at h1
  have hs : 0 ≤ √(1 - unifZOf ζ ^ 2) := Real.sqrt_nonneg _
  have hs1 : √(1 - unifZOf ζ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hle : 2 / 3 * ζ ^ (3 / 2 : ℝ) ≤ Real.log (2 / unifZOf ζ) := by
    rw [h1, h2]
    have : Real.log ((1 + √(1 - unifZOf ζ ^ 2)) / unifZOf ζ) ≤ Real.log (2 / unifZOf ζ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hz.le)
    linarith
  have := Real.exp_le_exp.2 hle
  rw [Real.exp_log (by positivity)] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [le_div_iff₀ hz] at this
  linarith

theorem sqrt_sq_unifZOf_sub_one_ge {ζ : ℝ} (hζ : ζ < 0) :
    2 / 3 * (-ζ) ^ (3 / 2 : ℝ) ≤ √(unifZOf ζ ^ 2 - 1) := by
  have h1 := (one_lt_unifZOf hζ).le
  obtain ⟨e1, e2⟩ := dlmf_10_20_3 h1
  rw [unifZeta_unifZOf] at e1
  rw [e1, e2]
  have : 0 ≤ Real.arccos (1 / unifZOf ζ) := Real.arccos_nonneg _
  linarith

theorem inv_sqrt_le_of_neg {ζ : ℝ} (hζ : ζ < 0) :
    (√(unifZOf ζ ^ 2 - 1))⁻¹ ≤ 3 / 2 * (-ζ) ^ (-(3 / 2) : ℝ) := by
  have h := sqrt_sq_unifZOf_sub_one_ge hζ
  have ha : 0 < (-ζ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (neg_pos.2 hζ) _
  rw [Real.rpow_neg (neg_pos.2 hζ).le, inv_le_comm₀ (lt_of_lt_of_le (by positivity) h)
    (by positivity)]
  calc (3 / 2 * ((-ζ) ^ (3 / 2 : ℝ))⁻¹)⁻¹ = 2 / 3 * (-ζ) ^ (3 / 2 : ℝ) := by field_simp
    _ ≤ _ := h

/-! ### The functions as polynomial evaluations -/

/-- The point `(w, y, p)` for `ζ > 0`. -/
noncomputable def ptPos (ζ : ℝ) : Fin 3 → ℝ := ![√ζ, (√ζ)⁻¹, (√(1 - unifZOf ζ ^ 2))⁻¹]

/-- The point `(w, y, p)` for `ζ < 0` (DLMF's branches). -/
noncomputable def ptNeg (ζ : ℝ) : Fin 3 → ℂ :=
  ![-I * (√(-ζ) : ℂ), I * ((√(-ζ))⁻¹ : ℝ), I * ((√(unifZOf ζ ^ 2 - 1))⁻¹ : ℝ)]

theorem ufEvPos_mk {ζ : ℝ} (hζ : 0 < ζ) (f : UfPoly) :
    ufEvPos ζ hζ (Ideal.Quotient.mk _ f) = MvPolynomial.eval (ptPos ζ) f := rfl

theorem ufEvNeg_mk {ζ : ℝ} (hζ : ζ < 0) (f : UfPoly) :
    ufEvNeg ζ hζ (Ideal.Quotient.mk _ f) = MvPolynomial.aeval (ptNeg ζ) f := rfl

theorem ueι_ueD_ueD (F : UfQ) : ueι (ueD (ueD F)) = ufD (ufD (ueι F)) := by
  rw [← ufD_ueι, ← ufD_ueι]

theorem ufD_ufD_mk (f : UfPoly) :
    ufD (ufD (Ideal.Quotient.mk _ f)) = Ideal.Quotient.mk _ (ufDpoly (ufDpoly f)) := by
  rw [ufD_mk, ufD_mk]

/-- The three ingredients at `ζ ≠ 0` as values of `ueEv`. -/
theorem unifG_eq_ueEv (k : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    unifPsiL ζ * unifAc k ζ - deriv (deriv (unifAc k)) ζ =
      ueEv ζ hζ uePsi16 / 16 * ueEv ζ hζ (ueA k) - ueEv ζ hζ (ueD (ueD (ueA k))) := by
  rw [unifPsiL_eq hζ, unifAc_eq hζ, deriv_deriv_eq_ueFun (fun t ht => (unifAc_eq ht).symm) hζ,
    unifPsi, unifA, ueFun_eq hζ, ueFun_eq hζ, ueFun_eq hζ]

theorem unifG_eq_pos (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifPsiL ζ * unifAc k ζ - deriv (deriv (unifAc k)) ζ =
      MvPolynomial.eval (ptPos ζ) (ufGPoly k) := by
  rw [unifG_eq_ueEv k hζ.ne', ← ufEvPos_ueι hζ, ← ufEvPos_ueι hζ, ← ufEvPos_ueι hζ,
    ueι_ueD_ueD, ueι_ueA, ueι_uePsi16, ← mk_ufAkPoly, ufD_ufD_mk, ← mk_ufPsiPoly,
    ufEvPos_mk, ufEvPos_mk, ufEvPos_mk, ufGPoly]
  simp only [map_sub, map_mul, MvPolynomial.eval_C]
  ring

theorem unifG_eq_neg (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    ((unifPsiL ζ * unifAc k ζ - deriv (deriv (unifAc k)) ζ : ℝ) : ℂ) =
      MvPolynomial.aeval (ptNeg ζ) (ufGPoly k) := by
  rw [unifG_eq_ueEv k hζ.ne]
  push_cast
  rw [← ufEvNeg_ueι hζ, ← ufEvNeg_ueι hζ, ← ufEvNeg_ueι hζ,
    ueι_ueD_ueD, ueι_ueA, ueι_uePsi16, ← mk_ufAkPoly, ufD_ufD_mk, ← mk_ufPsiPoly,
    ufEvNeg_mk, ufEvNeg_mk, ufEvNeg_mk, ufGPoly]
  simp only [map_sub, map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

theorem unifPsiL_eq_pos {ζ : ℝ} (hζ : 0 < ζ) :
    unifPsiL ζ = MvPolynomial.eval (ptPos ζ) (C (1 / 16) * ufPsiPoly) := by
  rw [unifPsiL_eq hζ.ne', unifPsi, ueFun_eq hζ.ne', ← ufEvPos_ueι hζ, ueι_uePsi16,
    ← mk_ufPsiPoly, ufEvPos_mk]
  simp only [map_mul, MvPolynomial.eval_C]; ring

theorem unifPsiL_eq_neg {ζ : ℝ} (hζ : ζ < 0) :
    (unifPsiL ζ : ℂ) = MvPolynomial.aeval (ptNeg ζ) (C (1 / 16) * ufPsiPoly) := by
  rw [unifPsiL_eq hζ.ne, unifPsi, ueFun_eq hζ.ne]
  push_cast
  rw [← ufEvNeg_ueι hζ, ueι_uePsi16, ← mk_ufPsiPoly, ufEvNeg_mk]
  simp only [map_mul, MvPolynomial.aeval_C, Complex.coe_algebraMap]
  push_cast; ring

/-! ### Size from weight as `ζ → −∞` -/

theorem norm_ptNeg_two_le {ζ : ℝ} (hζ : ζ < 0) :
    ‖ptNeg ζ 2‖ ≤ 3 / 2 * (√(-ζ)) ^ (-3 : ℤ) := by
  have h := inv_sqrt_le_of_neg hζ
  have hs : 0 < √(-ζ) := Real.sqrt_pos.2 (neg_pos.2 hζ)
  simp only [ptNeg, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine h.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (neg_pos.2 hζ).le]
  norm_num

/-- **A polynomial of weight `K` is `O(|ζ|^{K/2})` as `ζ → −∞`.** -/
theorem norm_aeval_ptNeg_le {K : ℤ} {f : UfPoly} (hf : UfWt (-3) K f) :
    ∃ C : ℝ, ∀ ζ ≤ -1, ‖MvPolynomial.aeval (ptNeg ζ) f‖ ≤ C * (√(-ζ)) ^ K := by
  refine ⟨∑ d ∈ f.support, |f.coeff d| * (3 / 2) ^ d 2, fun ζ hζ => ?_⟩
  have hζ0 : ζ < 0 := by linarith
  set s := √(-ζ)
  have hs1 : 1 ≤ s := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [Fin.prod_univ_three, norm_mul, norm_mul, norm_mul, Complex.coe_algebraMap,
    Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow, norm_pow]
  have h0 : ‖ptNeg ζ 0‖ = s := by
    simp [ptNeg, s, Real.sqrt_nonneg]
  have h1 : ‖ptNeg ζ 1‖ = s⁻¹ := by
    simp [ptNeg, s, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h0, h1]
  have h2 := norm_ptNeg_two_le hζ0
  have hK := hf d hd
  simp only [ufWtOf] at hK
  have hp : ‖ptNeg ζ 2‖ ^ d 2 ≤ (3 / 2 * s ^ (-3 : ℤ)) ^ d 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 _
  calc |f.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * ‖ptNeg ζ 2‖ ^ d 2)
      ≤ |f.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * (3 / 2 * s ^ (-3 : ℤ)) ^ d 2) := by gcongr
    _ = |f.coeff d| * (3 / 2) ^ d 2 * s ^ ((d 0 : ℤ) - d 1 + -3 * d 2) := by
        rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
          inv_zpow', ← zpow_mul, zpow_add₀ hs0.ne', zpow_sub₀ hs0.ne']
        field_simp
        rw [mul_assoc, ← zpow_add₀ hs0.ne', neg_add_cancel, zpow_zero, mul_one]
    _ ≤ |f.coeff d| * (3 / 2) ^ d 2 * s ^ K := by
        gcongr

/-! ### Size as `ζ → +∞` -/

theorem eval_ufPi (x : Fin 3 → ℝ) (f : UfPoly) :
    MvPolynomial.eval x (ufPi f) = MvPolynomial.eval ![x 0, x 1, 1] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ufPi]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [ufPi]

theorem abs_eval_le_of_wt0 {K : ℤ} {g : UfPoly} (hg : UfWt 0 K g) {s : ℝ} (hs : 1 ≤ s)
    {x : Fin 3 → ℝ} (h0 : x 0 = s) (h1 : x 1 = s⁻¹) (h2 : |x 2| ≤ 2) :
    |MvPolynomial.eval x g| ≤ (∑ d ∈ g.support, |g.coeff d| * 2 ^ d 2) * s ^ K := by
  have hs0 : 0 < s := by linarith
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [Fin.prod_univ_three, h0, h1, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
    abs_of_pos hs0, abs_of_pos (inv_pos.2 hs0)]
  have hK := hg d hd
  simp only [ufWtOf, zero_mul, add_zero] at hK
  have hp : |x 2| ^ d 2 ≤ 2 ^ d 2 := pow_le_pow_left₀ (abs_nonneg _) h2 _
  calc |g.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * |x 2| ^ d 2)
      ≤ |g.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * 2 ^ d 2) := by gcongr
    _ = |g.coeff d| * 2 ^ d 2 * s ^ ((d 0 : ℤ) - d 1) := by
        rw [zpow_sub₀ hs0.ne', zpow_natCast, zpow_natCast, inv_pow]; ring
    _ ≤ |g.coeff d| * 2 ^ d 2 * s ^ K := by gcongr

theorem pow_sub_one_le {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (n : ℕ) :
    |p ^ n - 1| ≤ n * 2 ^ n * (p - 1) := by
  have h := geom_sum_mul p n
  have hs : ∑ i ∈ Finset.range n, p ^ i ≤ n * 2 ^ n := by
    calc ∑ i ∈ Finset.range n, p ^ i ≤ ∑ i ∈ Finset.range n, (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun i hi => (pow_le_pow_left₀ (by linarith) hp2 i).trans
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le)
      _ = n * 2 ^ n := by simp
  have hpos : 0 ≤ p ^ n - 1 := by linarith [one_le_pow₀ hp (n := n)]
  rw [abs_of_nonneg hpos, ← h]
  exact mul_le_mul_of_nonneg_right hs (by linarith)

theorem abs_eval_sub_le (f : UfPoly) {s p : ℝ} (hs : 1 ≤ s) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    |MvPolynomial.eval ![s, s⁻¹, p] f - MvPolynomial.eval ![s, s⁻¹, 1] f| ≤
      (∑ d ∈ f.support, |f.coeff d| * (d 2 * 2 ^ d 2)) * s ^ f.totalDegree * (p - 1) := by
  have hs0 : 0 < s := by linarith
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  rw [← mul_sub, show s ^ d 0 * s⁻¹ ^ d 1 * p ^ d 2 - s ^ d 0 * s⁻¹ ^ d 1 =
    s ^ d 0 * s⁻¹ ^ d 1 * (p ^ d 2 - 1) by ring, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos hs0, abs_of_pos (inv_pos.2 hs0)]
  have hd0 : d 0 ≤ f.totalDegree := by
    have := MvPolynomial.le_totalDegree hd
    refine le_trans ?_ this
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
  have e1 : s ^ d 0 ≤ s ^ f.totalDegree := pow_le_pow_right₀ hs hd0
  have e2 : s⁻¹ ^ d 1 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs)
  have e3 := pow_sub_one_le hp hp2 (d 2)
  calc |f.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * |p ^ d 2 - 1|)
      ≤ |f.coeff d| * (s ^ f.totalDegree * 1 * (d 2 * 2 ^ d 2 * (p - 1))) := by
        gcongr
    _ = |f.coeff d| * (d 2 * 2 ^ d 2) * s ^ f.totalDegree * (p - 1) := by ring

/-- For `ζ ≥ 4`: `1 ≤ p ≤ 2` and `p − 1 ≤ 8e^{−(4/3)ζ^{3/2}}`. -/
theorem ptPos_two_bounds {ζ : ℝ} (hζ : 4 ≤ ζ) :
    1 ≤ ptPos ζ 2 ∧ ptPos ζ 2 ≤ 2 ∧ ptPos ζ 2 - 1 ≤ 8 * Real.exp (-(4 / 3 * ζ ^ (3 / 2 : ℝ))) := by
  have hζ0 : 0 < ζ := by linarith
  have hz := unifZOf_le_exp hζ0
  have hz0 := unifZOf_pos ζ
  set z := unifZOf ζ
  set E := Real.exp (-(2 / 3 * ζ ^ (3 / 2 : ℝ)))
  have hx : 8 ≤ ζ ^ (3 / 2 : ℝ) := by
    calc (8 : ℝ) = 4 ^ (3 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ζ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hζ (by norm_num)
  have hE : E ≤ 1 / 4 := by
    have h1 : 16 / 3 ≤ 2 / 3 * ζ ^ (3 / 2 : ℝ) := by linarith
    have h2 : 1 + 16 / 3 ≤ Real.exp (2 / 3 * ζ ^ (3 / 2 : ℝ)) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    show Real.exp (-(2 / 3 * ζ ^ (3 / 2 : ℝ))) ≤ 1 / 4
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hE0 : 0 < E := Real.exp_pos _
  have hz2 : z ^ 2 ≤ 4 * E ^ 2 := by nlinarith
  have hz2' : z ^ 2 ≤ 1 / 4 := by nlinarith
  have h1z : 3 / 4 ≤ 1 - z ^ 2 := by linarith
  have hq : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hq1 : √(1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hq2 : 1 / 2 ≤ √(1 - z ^ 2) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp : ptPos ζ 2 = (√(1 - z ^ 2))⁻¹ := rfl
  have hsq : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]; exact one_le_inv_iff₀.2 ⟨hq, hq1⟩
  · rw [hp, inv_le_comm₀ hq (by norm_num)]; linarith
  · rw [hp]
    have hE2 : E ^ 2 = Real.exp (-(4 / 3 * ζ ^ (3 / 2 : ℝ))) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [← hE2]
    -- `p − 1 ≤ (p² − 1) = z²/(1 − z²) ≤ (4/3)z²`
    have hp1 : 1 ≤ (√(1 - z ^ 2))⁻¹ := one_le_inv_iff₀.2 ⟨hq, hq1⟩
    have : (√(1 - z ^ 2))⁻¹ - 1 ≤ ((√(1 - z ^ 2))⁻¹) ^ 2 - 1 := by nlinarith
    refine this.trans ?_
    rw [inv_pow, hsq, inv_eq_one_div, div_sub_one (by linarith),
      div_le_iff₀ (by linarith)]
    nlinarith

theorem exp_decay_bound (N : ℕ) :
    ∃ C : ℝ, ∀ ζ ≥ 1, (√ζ) ^ N * Real.exp (-(4 / 3 * ζ ^ (3 / 2 : ℝ))) ≤
      C * (√ζ) ^ (-4 : ℤ) := by
  refine ⟨((N + 4).factorial : ℝ), fun ζ hζ => ?_⟩
  have hs : 1 ≤ √ζ := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hζ
  have hs0 : 0 < √ζ := by linarith
  set x := ζ ^ (3 / 2 : ℝ)
  have hx : √ζ ≤ x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hζ (by norm_num)
  have hx0 : 0 ≤ x := by positivity
  have hexp := Real.pow_div_factorial_le_exp x hx0 (N + 4)
  have h1 : (√ζ) ^ (N + 4) ≤ x ^ (N + 4) := pow_le_pow_left₀ hs0.le hx _
  have h2 : Real.exp (-(4 / 3 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  have hfac : (0 : ℝ) < (N + 4).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (√ζ) ^ N * Real.exp (-(4 / 3 * x)) * √ζ ^ 4 = (√ζ) ^ (N + 4) * Real.exp (-(4 / 3 * x)) := by
        ring
    _ ≤ x ^ (N + 4) * Real.exp (-x) := by gcongr
    _ ≤ (N + 4).factorial := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        rw [div_le_iff₀ hfac] at hexp
        linarith

/-- **As `ζ → +∞`**: if the `p = 1` projection has weight `K`, the polynomial is
`O(ζ^{K/2} + ζ^{−2})`. -/
theorem abs_eval_ptPos_le {K : ℤ} {f : UfPoly} (hf : UfWt 0 K (ufPi f)) :
    ∃ C : ℝ, ∀ ζ ≥ 4, |MvPolynomial.eval (ptPos ζ) f| ≤ C * ((√ζ) ^ K + (√ζ) ^ (-4 : ℤ)) := by
  obtain ⟨C₁, hC₁⟩ := exp_decay_bound f.totalDegree
  set A := ∑ d ∈ (ufPi f).support, |(ufPi f).coeff d| * 2 ^ d 2
  set B := ∑ d ∈ f.support, |f.coeff d| * (d 2 * 2 ^ d 2)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hC₁0 : 0 ≤ C₁ := by
    have := hC₁ 1 le_rfl; simp at this; linarith [Real.exp_pos (-(4 / 3 : ℝ))]
  refine ⟨max A (8 * B * C₁), fun ζ hζ => ?_⟩
  have hζ0 : 0 < ζ := by linarith
  have hs : 1 ≤ √ζ := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hp1, hp2, hp3⟩ := ptPos_two_bounds hζ
  have hpt : ptPos ζ = ![√ζ, (√ζ)⁻¹, ptPos ζ 2] := by
    ext i; fin_cases i <;> rfl
  -- the projection
  have e1 : |MvPolynomial.eval (ptPos ζ) (ufPi f)| ≤ A * (√ζ) ^ K :=
    abs_eval_le_of_wt0 hf hs rfl rfl (by rw [abs_of_nonneg (by linarith)]; exact hp2)
  rw [eval_ufPi] at e1
  -- the difference
  have e2 := abs_eval_sub_le f hs hp1 hp2
  have e3 := hC₁ ζ (by linarith)
  have hd : |MvPolynomial.eval (ptPos ζ) f - MvPolynomial.eval ![ptPos ζ 0, ptPos ζ 1, 1] f| ≤
      8 * B * C₁ * (√ζ) ^ (-4 : ℤ) := by
    rw [hpt]
    refine e2.trans ?_
    calc B * √ζ ^ f.totalDegree * (ptPos ζ 2 - 1)
        ≤ B * √ζ ^ f.totalDegree * (8 * Real.exp (-(4 / 3 * ζ ^ (3 / 2 : ℝ)))) := by gcongr
      _ = 8 * B * (√ζ ^ f.totalDegree * Real.exp (-(4 / 3 * ζ ^ (3 / 2 : ℝ)))) := by ring
      _ ≤ 8 * B * (C₁ * √ζ ^ (-4 : ℤ)) := by gcongr
      _ = _ := by ring
  have hs0 : 0 < √ζ := by linarith
  have hK0 : 0 ≤ √ζ ^ K := zpow_nonneg hs0.le _
  have h40 : 0 ≤ √ζ ^ (-4 : ℤ) := zpow_nonneg hs0.le _
  have htri := abs_sub_abs_le_abs_sub (MvPolynomial.eval (ptPos ζ) f)
    (MvPolynomial.eval ![ptPos ζ 0, ptPos ζ 1, 1] f)
  calc |MvPolynomial.eval (ptPos ζ) f|
      ≤ |MvPolynomial.eval ![ptPos ζ 0, ptPos ζ 1, 1] f| +
        |MvPolynomial.eval (ptPos ζ) f - MvPolynomial.eval ![ptPos ζ 0, ptPos ζ 1, 1] f| := by
        linarith
    _ ≤ A * √ζ ^ K + 8 * B * C₁ * √ζ ^ (-4 : ℤ) := add_le_add e1 hd
    _ ≤ max A (8 * B * C₁) * (√ζ ^ K + √ζ ^ (-4 : ℤ)) := by
        have := le_max_left A (8 * B * C₁)
        have := le_max_right A (8 * B * C₁)
        nlinarith

/-! ### Integrability of `|G(ζ)| |ζ|^{−1/2}` -/

theorem integrableOn_Icc_inv_sqrt {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun v => (√v)⁻¹) (Icc 0 R) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num) (a := 0) (b := R))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR] at h
  refine h.congr_fun (fun v hv => ?_) measurableSet_Icc
  rcases hv.1.lt_or_eq with h0 | h0
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le]
  · subst h0; simp

/-- Integrability on `[0, ∞)` from `O(v^{−1/2})` near `0` and `O(v^{−5/2})` at `∞`. -/
theorem integrableOn_Ici_of_bounds {F : ℝ → ℝ} (hF : Measurable F) {M C R : ℝ} (hR : 1 ≤ R)
    (h0 : ∀ v ∈ Icc 0 R, |F v| ≤ M * (√v)⁻¹) (h1 : ∀ v, R ≤ v → |F v| ≤ C * v ^ (-(5 / 2) : ℝ)) :
    IntegrableOn F (Ici 0) := by
  have hsplit : Ici (0 : ℝ) = Icc 0 R ∪ Ioi R := by
    ext v; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]; constructor
    · intro hv; by_cases h : v ≤ R
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr (not_le.1 h)
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' ((integrableOn_Icc_inv_sqrt (by linarith)).const_mul M)
      hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [Real.norm_eq_abs]; exact h0 v hv
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -(5 / 2)) (by norm_num)
      (by linarith)).const_mul C) hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs]; exact h1 v (le_of_lt hv)

/-- **Integrability from decay**: `G` continuous with `|G(ζ)| ≤ C|ζ|^{−2}` for `|ζ| ≥ R` gives
`∫_ℝ |G| |ζ|^{−1/2} < ∞`. -/
theorem integrable_of_decay {G : ℝ → ℝ} (hG : Continuous G) {C R : ℝ} (hR : 1 ≤ R)
    (h : ∀ ζ, R ≤ |ζ| → |G ζ| ≤ C * |ζ| ^ (-2 : ℤ)) :
    IntegrableOn (fun v => |G v| / √|v|) univ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (-R) R))
  have hmeas : ∀ F : ℝ → ℝ, Continuous F → Measurable fun v => |F v| / √|v| := fun F hF =>
    (hF.abs.measurable).div (Real.continuous_sqrt.comp continuous_abs).measurable
  -- the two halves
  have half : ∀ F : ℝ → ℝ, Continuous F → (∀ v ∈ Icc 0 R, |F v| ≤ M) →
      (∀ v, R ≤ v → |F v| ≤ C * v ^ (-2 : ℤ)) → IntegrableOn (fun v => |F v| / √|v|) (Ici 0) :=
    fun F hF hb ht => integrableOn_Ici_of_bounds (hmeas F hF) hR (M := M) (C := C)
      (fun v hv => by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hv.1, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hb v hv) (by positivity))
      (fun v hv => by
        have hv0 : 0 < v := by linarith
        rw [abs_of_nonneg (by positivity), abs_of_pos hv0, div_eq_mul_inv]
        calc |F v| * (√v)⁻¹ ≤ C * v ^ (-2 : ℤ) * (√v)⁻¹ :=
              mul_le_mul_of_nonneg_right (ht v hv) (by positivity)
          _ = C * v ^ (-(5 / 2) : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv0.le, ← Real.rpow_intCast,
                mul_assoc, ← Real.rpow_add hv0]
              norm_num)
  have hpos := half G hG (fun v hv => by
      have := hM v ⟨by linarith [hv.1], hv.2⟩; rwa [Real.norm_eq_abs] at this)
    (fun v hv => by
      have := h v (by rwa [abs_of_nonneg (a := v) (by linarith)])
      rwa [abs_of_nonneg (a := v) (by linarith)] at this)
  have hneg := half (fun v => G (-v)) (hG.comp continuous_neg) (fun v hv => by
      have := hM (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩; rwa [Real.norm_eq_abs] at this)
    (fun v hv => by
      have := h (-v) (by rw [abs_neg, abs_of_nonneg (a := v) (by linarith)]; exact hv)
      rwa [abs_neg, abs_of_nonneg (a := v) (by linarith)] at this)
  have hneg' : IntegrableOn (fun v => |G v| / √|v|) (Iic 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      measurableEmbedding_neg (f := fun v => |G v| / √|v|) (s := Iic 0)
    rw [← this]
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext v; simp
    rw [hpre]
    refine hneg.congr_fun (fun v _ => ?_) measurableSet_Ici
    simp
  have hU : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by ext v; simp
  rw [hU]
  exact hneg'.union hpos

theorem sqrt_zpow_neg_four {a : ℝ} (ha : 0 < a) : (√a) ^ (-4 : ℤ) = a ^ (-2 : ℤ) := by
  rw [show (-4 : ℤ) = 2 * (-2) by norm_num, zpow_mul, show ((√a) ^ (2 : ℤ)) = a by
    rw [zpow_ofNat]; exact Real.sq_sqrt ha.le]

/-- Decay `O(|ζ|^{−2})` at both ends from the weights. -/
theorem decay_of_wt {f : UfPoly} (hneg : UfWt (-3) (-4) f) (hpos : UfWt 0 (-4) (ufPi f))
    {G : ℝ → ℝ} (hGp : ∀ ζ, 0 < ζ → G ζ = MvPolynomial.eval (ptPos ζ) f)
    (hGn : ∀ ζ, ζ < 0 → (G ζ : ℂ) = MvPolynomial.aeval (ptNeg ζ) f) :
    ∃ C : ℝ, ∀ ζ, 4 ≤ |ζ| → |G ζ| ≤ C * |ζ| ^ (-2 : ℤ) := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le hneg
  obtain ⟨C₂, h₂⟩ := abs_eval_ptPos_le hpos
  refine ⟨max C₁ (2 * C₂), fun ζ hζ => ?_⟩
  rcases le_or_gt 0 ζ with h0 | h0
  · rw [abs_of_nonneg h0] at hζ ⊢
    have hζ0 : 0 < ζ := by linarith
    rw [hGp ζ hζ0]
    refine (h₂ ζ hζ).trans ?_
    rw [sqrt_zpow_neg_four hζ0]
    have hp : 0 ≤ ζ ^ (-2 : ℤ) := zpow_nonneg h0 _
    have := le_max_right C₁ (2 * C₂)
    nlinarith
  · rw [abs_of_neg h0] at hζ ⊢
    have := h₁ ζ (by linarith)
    rw [← hGn ζ h0, Complex.norm_real, Real.norm_eq_abs, sqrt_zpow_neg_four (by linarith)] at this
    refine this.trans ?_
    have hp : 0 ≤ (-ζ) ^ (-2 : ℤ) := zpow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp

/-- **`𝒱(|ζ|^{1/2}B₀) < ∞`** for Bessel's `ψ` (§2.8(iii) hypothesis): `∫_ℝ |ψ||ζ|^{−1/2} < ∞`. -/
theorem integrable_unifPsiL : IntegrableOn (fun v => |unifPsiL v| / √|v|) univ := by
  have hneg : UfWt (-3) (-4) (C (1 / 16) * ufPsiPoly) := UfWt.psiPoly.C_mul _
  have hpos : UfWt 0 (-4) (ufPi (C (1 / 16) * ufPsiPoly)) := by
    rw [map_mul]
    have : ufPi (C (1 / 16)) = C (1 / 16) := by simp [ufPi]
    rw [this]; exact UfWt.psiPoly_pos.C_mul _
  obtain ⟨C, hC⟩ := decay_of_wt hneg hpos (G := unifPsiL) (fun ζ h => unifPsiL_eq_pos h)
    (fun ζ h => unifPsiL_eq_neg h)
  exact integrable_of_decay contDiff_unifPsiL.continuous (by norm_num) hC

/-- **`𝒱(|ζ|^{1/2}B_k) < ∞`** for Bessel's coefficients: `∫_ℝ |ψA_k − A_k″||ζ|^{−1/2} < ∞`. -/
theorem integrable_unifG (k : ℕ) :
    IntegrableOn (fun v => |unifPsiL v * unifAc k v - deriv (deriv (unifAc k)) v| / √|v|) univ := by
  obtain ⟨C, hC⟩ := decay_of_wt (UfWt.gPoly_neg k) (UfWt.gPoly_pos k)
    (G := fun v => unifPsiL v * unifAc k v - deriv (deriv (unifAc k)) v)
    (fun ζ h => unifG_eq_pos k h) (fun ζ h => unifG_eq_neg k h)
  exact integrable_of_decay (contDiff_unifPsiL.continuous.mul (contDiff_unifAc k).continuous
    |>.sub ((contDiff_unifAc k).iterate_deriv 2).continuous) (by norm_num) hC

end Azurite.DLMF
