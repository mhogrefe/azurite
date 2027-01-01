/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxSize

@[expose] public section

/-!
# Weighted polynomials at complex points

If `f` has weight `K` for the grading `(1, −1, c)` (`UfWt c K f`) and `|x₀| = s ≥ 1`,
`|x₁| = s⁻¹`, `|x₂| ≤ Bs^c`, then `|f(x)| ≤ C s^K` (`norm_aeval_le_of_wt`); and
`|f(x₀, x₁, x₂) − f(x₀, x₁, 1)| ≤ C s^{deg f}|x₂ − 1|` for `|x₂| ≤ 2` (`norm_aeval_sub_le`).
At `ptC z` (`|w| = |ζ|^{1/2}`, `p = (1 − z²)^{−1/2}`) this gives `|f(ptC z)| ≤ C|ζ|^{−2}` both for
`|z| ≥ 10⁴` (`c = −3`) and for `|z| ≤ e^{−16}` (`c = 0` after `p ↦ 1`) for `f = ψ`, `ψA_k − A_k″`.
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

theorem aeval_eq_sum (x : Fin 3 → ℂ) (f : UfPoly) :
    aeval (R := ℝ) x f = ∑ d ∈ f.support, (f.coeff d : ℂ) * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_three, Complex.coe_algebraMap]

/-- **Weighted evaluation bound.** -/
theorem norm_aeval_le_of_wt {c K : ℤ} {f : UfPoly} (hf : UfWt c K f) {x : Fin 3 → ℂ} {s B : ℝ}
    (hs : 1 ≤ s) (hB : 0 ≤ B) (h0 : ‖x 0‖ = s) (h1 : ‖x 1‖ = s⁻¹) (h2 : ‖x 2‖ ≤ B * s ^ c) :
    ‖aeval (R := ℝ) x f‖ ≤ (∑ d ∈ f.support, |f.coeff d| * B ^ d 2) * s ^ K := by
  have hs0 : 0 < s := by linarith
  rw [aeval_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, h0, h1]
  have hK := hf d hd
  simp only [ufWtOf] at hK
  have hp : ‖x 2‖ ^ d 2 ≤ (B * s ^ c) ^ d 2 := pow_le_pow_left₀ (norm_nonneg _) h2 _
  calc |f.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * ‖x 2‖ ^ d 2)
      ≤ |f.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * (B * s ^ c) ^ d 2) := by gcongr
    _ = |f.coeff d| * B ^ d 2 * s ^ ((d 0 : ℤ) - d 1 + c * d 2) := by
        rw [mul_pow, ← zpow_natCast (s ^ c), ← zpow_mul, ← zpow_natCast s (d 0),
          ← zpow_natCast s⁻¹ (d 1), inv_zpow', zpow_add₀ hs0.ne', zpow_sub₀ hs0.ne', zpow_neg]
        rw [mul_comm c]
        field_simp
    _ ≤ |f.coeff d| * B ^ d 2 * s ^ K := by gcongr

theorem norm_pow_sub_one_le {p : ℂ} (hp : ‖p‖ ≤ 2) (n : ℕ) :
    ‖p ^ n - 1‖ ≤ n * 2 ^ n * ‖p - 1‖ := by
  have h := geom_sum_mul p n
  have hs : ‖∑ i ∈ Finset.range n, p ^ i‖ ≤ n * 2 ^ n := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range n, ‖p ^ i‖ ≤ ∑ i ∈ Finset.range n, (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun i hi => by
            rw [norm_pow]
            exact (pow_le_pow_left₀ (norm_nonneg _) hp i).trans
              (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le)
      _ = n * 2 ^ n := by simp
  rw [← h, norm_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

/-- **Replacing `p` by `1`.** -/
theorem norm_aeval_sub_le (f : UfPoly) {x : Fin 3 → ℂ} {s : ℝ} (hs : 1 ≤ s) (h0 : ‖x 0‖ = s)
    (h1 : ‖x 1‖ = s⁻¹) (h2 : ‖x 2‖ ≤ 2) :
    ‖aeval (R := ℝ) x f - aeval (R := ℝ) ![x 0, x 1, 1] f‖ ≤
      (∑ d ∈ f.support, |f.coeff d| * (d 2 * 2 ^ d 2)) * s ^ f.totalDegree * ‖x 2 - 1‖ := by
  have hs0 : 0 < s := by linarith
  rw [aeval_eq_sum, aeval_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, one_pow, mul_one]
  rw [← mul_sub, show x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2 - x 0 ^ d 0 * x 1 ^ d 1 =
    x 0 ^ d 0 * x 1 ^ d 1 * (x 2 ^ d 2 - 1) by ring, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, h0, h1]
  have hd0 : d 0 ≤ f.totalDegree := by
    have := MvPolynomial.le_totalDegree hd
    refine le_trans ?_ this
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
  have e1 : s ^ d 0 ≤ s ^ f.totalDegree := pow_le_pow_right₀ hs hd0
  have e2 : s⁻¹ ^ d 1 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs)
  have e3 := norm_pow_sub_one_le h2 (d 2)
  calc |f.coeff d| * (s ^ d 0 * s⁻¹ ^ d 1 * ‖x 2 ^ d 2 - 1‖)
      ≤ |f.coeff d| * (s ^ f.totalDegree * 1 * (d 2 * 2 ^ d 2 * ‖x 2 - 1‖)) := by gcongr
    _ = _ := by ring

theorem aeval_ufPi (x : Fin 3 → ℂ) (f : UfPoly) :
    aeval (R := ℝ) x (ufPi f) = aeval (R := ℝ) ![x 0, x 1, 1] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ufPi]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [ufPi]

/-! ### At `ptC z` -/

theorem UpPt.ne_one {z : ℂ} (h : UpPt z) : z ≠ 1 := by
  rintro rfl; rcases h with h | ⟨_, _, h⟩ <;> simp at h

theorem norm_ptC0 {z : ℂ} (h : UpPt z) : ‖ptC z 0‖ = Real.sqrt ‖zetaCut z‖ := by
  have hs := h.mem_slitPlane
  have e : ‖ptC z 0‖ ^ 2 = ‖zetaCut z‖ := by
    simp only [ptC, Matrix.cons_val_zero]
    rw [← norm_pow, mul_pow, cw_sq, qCut_sq hs]
  rw [← e, Real.sqrt_sq (norm_nonneg _)]

theorem norm_ptC1 {z : ℂ} (h : UpPt z) : ‖ptC z 1‖ = (Real.sqrt ‖zetaCut z‖)⁻¹ := by
  rw [← norm_ptC0 h]; simp [ptC]

theorem norm_ptC2 (z : ℂ) : ‖ptC z 2‖ = ‖cw z‖⁻¹ := by simp [ptC]

/-- `‖ζ‖ ≥ 1` once `|φ| ≥ 2/3`. -/
theorem one_le_norm_zetaCut {z : ℂ} (h : UpPt z) (hφ : 2 / 3 ≤ ‖phiC z‖) : 1 ≤ ‖zetaCut z‖ := by
  have e := norm_zetaCut_rpow h
  by_contra hc; push Not at hc
  have := Real.rpow_lt_one (norm_nonneg _) hc (by norm_num : (0 : ℝ) < 3 / 2)
  linarith

theorem sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 4 = x ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx]

/-- **`|f(ptC z)| ≤ C|ζ|^{−2}` for `|z| ≥ 10⁴`.** -/
theorem norm_aeval_ptC_far {f : UfPoly} (hf : UfWt (-3) (-4) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    UpPt z → 10000 ≤ ‖z‖ → ‖aeval (R := ℝ) (ptC z) f‖ ≤ C * (‖zetaCut z‖ ^ 2)⁻¹ := by
  refine ⟨∑ d ∈ f.support, |f.coeff d| * 6 ^ d 2, by positivity, fun z h hz => ?_⟩
  obtain ⟨hφ1, hφ2⟩ := norm_phiC_far hz
  have hζ1 := one_le_norm_zetaCut h (by linarith)
  have e := norm_zetaCut_rpow h
  set s := Real.sqrt ‖zetaCut z‖
  have hs : 1 ≤ s := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hζ1
  have hs0 : 0 < s := by linarith
  have hs3 : s ^ 3 ≤ 3 * ‖z‖ := by rw [sqrt_pow_three (norm_nonneg _), e]; linarith
  -- `|p| = |cw|⁻¹ ≤ 2/|z| ≤ 6/s³`
  have hcw : ‖z‖ / 2 ≤ ‖cw z‖ := by
    have h2 := norm_cw_sq z
    have : ‖z‖ ^ 2 - 1 ≤ ‖1 - z ^ 2‖ := by
      have := norm_sub_norm_le (z ^ 2) 1
      rw [norm_pow, norm_one, norm_sub_rev] at this; linarith
    nlinarith [norm_nonneg (cw z)]
  have hz0 : 0 < ‖z‖ := by linarith
  have h2 : ‖ptC z 2‖ ≤ 6 * s ^ (-3 : ℤ) := by
    rw [norm_ptC2, zpow_neg]
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have : 1 ≤ ‖z‖ / 2 * (6 * (s ^ 3)⁻¹) := by
      rw [show ‖z‖ / 2 * (6 * (s ^ 3)⁻¹) = 3 * ‖z‖ / s ^ 3 by field_simp; ring]
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (1 : ℝ) ≤ ‖z‖ / 2 * (6 * (s ^ 3)⁻¹) := this
      _ ≤ ‖cw z‖ * (6 * (s ^ 3)⁻¹) := by gcongr
      _ = 6 * (s ^ 3)⁻¹ * ‖cw z‖ := by ring
  have hb := norm_aeval_le_of_wt hf hs (by norm_num) (norm_ptC0 h) (norm_ptC1 h) h2
  refine hb.trans (le_of_eq ?_)
  rw [zpow_neg]; norm_cast; rw [show s ^ 4 = ‖zetaCut z‖ ^ 2 from sqrt_pow_four (norm_nonneg _)]

/-- **`|f(ptC z)| ≤ C|ζ|^{−2}` for `|z| ≤ e^{−16}`** (`f` of weight `−4` after `p ↦ 1`). -/
theorem norm_aeval_ptC_near {f : UfPoly} (hf : UfWt 0 (-4) (ufPi f)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    UpPt z → ‖z‖ ≤ Real.exp (-16) → ‖aeval (R := ℝ) (ptC z) f‖ ≤ C * (‖zetaCut z‖ ^ 2)⁻¹ := by
  set Cπ := ∑ d ∈ (ufPi f).support, |(ufPi f).coeff d| * 2 ^ d 2
  set Cf := ∑ d ∈ f.support, |f.coeff d| * (d 2 * 2 ^ d 2)
  set M := f.totalDegree + 4
  have hCπ : 0 ≤ Cπ := by positivity
  have hCf : 0 ≤ Cf := by positivity
  refine ⟨Cπ + 2 * Cf * (3 ^ M * M.factorial), by positivity, fun z h hz => ?_⟩
  have hz0 := h.ne_zero
  have hr0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨hφ1, hφ2⟩ := norm_phiC_near hz0 hz
  set L := -Real.log ‖z‖
  have hL : 16 ≤ L := by
    have := Real.log_le_log hr0 hz; rw [Real.log_exp] at this; simp only [L]; linarith
  have hζ1 := one_le_norm_zetaCut h (by linarith)
  have e := norm_zetaCut_rpow h
  set s := Real.sqrt ‖zetaCut z‖
  have hs : 1 ≤ s := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hζ1
  have hs0 : 0 < s := by linarith
  -- `p` is close to `1`
  have hw := norm_cw_sub_one_le z
  have hr1 : ‖z‖ ≤ 1 := hz.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hr2 : ‖z‖ ^ 2 ≤ 1 / 4 := by
    have : ‖z‖ ≤ 1 / 2 := hz.trans (by
      have := Real.exp_le_exp.2 (by norm_num : (-16 : ℝ) ≤ -1)
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      linarith)
    nlinarith
  have hcw : 1 / 2 ≤ ‖cw z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cw z)
    rw [norm_one, norm_sub_rev] at this; linarith
  have hx2 : ‖ptC z 2‖ ≤ 2 := by
    rw [norm_ptC2, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hx21 : ‖ptC z 2 - 1‖ ≤ 2 * ‖z‖ ^ 2 := by
    have hc0 : cw z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [show ptC z 2 - 1 = (1 - cw z) / cw z by simp [ptC]; field_simp, norm_div, norm_sub_rev,
      div_le_iff₀ (by linarith)]
    nlinarith
  -- the two pieces
  have hπ := norm_aeval_le_of_wt hf hs (by norm_num : (0 : ℝ) ≤ 2) (norm_ptC0 h) (norm_ptC1 h)
    (by rw [zpow_zero, mul_one]; exact hx2)
  rw [aeval_ufPi] at hπ
  have hsub := norm_aeval_sub_le f hs (norm_ptC0 h) (norm_ptC1 h) hx2
  -- `s^{N+4}|z|² ≤ 3^M M!`
  have hζL : ‖zetaCut z‖ ≤ 3 * L := by
    have : ‖zetaCut z‖ ≤ ‖zetaCut z‖ ^ (3 / 2 : ℝ) := by
      calc ‖zetaCut z‖ = ‖zetaCut z‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hζ1 (by norm_num)
    linarith
  have hsM : s ^ M ≤ (3 * L) ^ M := by
    have hs2 : s ≤ ‖zetaCut z‖ := by
      rw [show ‖zetaCut z‖ = s ^ 2 by simp only [s]; rw [Real.sq_sqrt (norm_nonneg _)]]
      nlinarith
    exact pow_le_pow_left₀ hs0.le (hs2.trans hζL) M
  have hzL : ‖z‖ = Real.exp (-L) := by simp only [L, neg_neg]; rw [Real.exp_log hr0]
  have hexp : (3 * L) ^ M * ‖z‖ ^ 2 ≤ 3 ^ M * M.factorial := by
    have h1 := Real.pow_div_factorial_le_exp (x := L) (by linarith) M
    have hz2 : ‖z‖ ^ 2 ≤ Real.exp (-L) := by rw [← hzL]; nlinarith [norm_nonneg z]
    have hEL : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [mul_pow]
    calc 3 ^ M * L ^ M * ‖z‖ ^ 2 ≤ 3 ^ M * L ^ M * Real.exp (-L) := by gcongr
      _ = 3 ^ M * M.factorial * (L ^ M / M.factorial * Real.exp (-L)) := by
          field_simp
      _ ≤ 3 ^ M * M.factorial * (Real.exp L * Real.exp (-L)) := by gcongr
      _ = 3 ^ M * M.factorial := by rw [mul_comm (Real.exp L), hEL, mul_one]
  have hs4 : s ^ 4 = ‖zetaCut z‖ ^ 2 := sqrt_pow_four (norm_nonneg _)
  have hs4p : 0 < s ^ 4 := by positivity
  have hsubb : ‖aeval (R := ℝ) (ptC z) f - aeval (R := ℝ) ![ptC z 0, ptC z 1, 1] f‖ ≤
      2 * Cf * (3 ^ M * M.factorial) * (s ^ 4)⁻¹ := by
    refine hsub.trans ?_
    have hMf : s ^ f.totalDegree * s ^ 4 = s ^ M := by rw [← pow_add]
    rw [le_mul_inv_iff₀ hs4p]
    calc Cf * s ^ f.totalDegree * ‖ptC z 2 - 1‖ * s ^ 4 ≤ Cf * s ^ f.totalDegree * (2 * ‖z‖ ^ 2) *
          s ^ 4 := by gcongr
      _ = 2 * Cf * (s ^ M * ‖z‖ ^ 2) := by rw [← hMf]; ring
      _ ≤ 2 * Cf * ((3 * L) ^ M * ‖z‖ ^ 2) := by gcongr
      _ ≤ 2 * Cf * (3 ^ M * M.factorial) := by gcongr
  have hπ' : ‖aeval (R := ℝ) ![ptC z 0, ptC z 1, 1] f‖ ≤ Cπ * (s ^ 4)⁻¹ := by
    refine hπ.trans (le_of_eq ?_); simp only [zpow_neg, zpow_ofNat, Cπ]
  calc ‖aeval (R := ℝ) (ptC z) f‖ ≤ ‖aeval (R := ℝ) ![ptC z 0, ptC z 1, 1] f‖ +
        ‖aeval (R := ℝ) (ptC z) f - aeval (R := ℝ) ![ptC z 0, ptC z 1, 1] f‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ Cπ * (s ^ 4)⁻¹ + 2 * Cf * (3 ^ M * M.factorial) * (s ^ 4)⁻¹ := add_le_add hπ' hsubb
    _ = _ := by rw [hs4]; ring

end Azurite.DLMF
