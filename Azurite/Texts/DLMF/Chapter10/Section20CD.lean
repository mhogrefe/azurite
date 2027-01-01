/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20FormalD
public import Azurite.Texts.DLMF.Chapter10.Section20YBi

@[expose] public section

/-!
# `C_k(ζ)`, `D_k(ζ)` (DLMF 10.20.12–10.20.13) as functions

`C_k = A_k′ + ζB_k + χA_k`, `D_k = A_k + B_{k−1}′ + χB_{k−1}` with `χ = q′/(2q)` are `C^∞` on `ℝ`
(`unifCc`, `unifDc`); for `0 < z < 1` and `z > 1` they are DLMF's 10.20.12–10.20.13
(`unifCc_eq_pos`, `unifCc_eq_neg`, `unifDc_eq_pos`, `unifDc_eq_neg`). Growth:
`C_k = O(1 + |ζ|^{1/2})`, `D_k` and `A_k′ + χA_k` bounded (weights).
-/

open MvPolynomial Set Complex
open scoped ContDiff

namespace Azurite.DLMF

/-! ### `χ = q′/(2q)` -/

/-- `χ(ζ) = q′(ζ)/(2q(ζ))`. -/
noncomputable def unifChi (ζ : ℝ) : ℝ := deriv unifQ ζ / (2 * unifQ ζ)

theorem contDiff_deriv_of {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  hf.iterate_deriv 1

theorem contDiff_unifChi : ContDiff ℝ ∞ unifChi :=
  (contDiff_deriv_of contDiff_unifQ).div (contDiff_const.mul contDiff_unifQ)
    fun ζ => by have := unifQ_pos ζ; positivity

/-- `χ` in the even coordinates `(ζ, ζ⁻¹, q)`: `ζ⁻¹/4 + (q − q³ζ⁻¹)/2`. -/
noncomputable def ueChi : UfQ :=
  algebraMap ℝ UfQ (1 / 4) * ufY + algebraMap ℝ UfQ (1 / 2) * (ufP - ufP ^ 3 * ufY)

theorem ueι_ueChi : ueι ueChi = ufChi := by
  simp only [ueChi, ufChi, map_add, map_mul, map_sub, map_pow, ueι_algebraMap, ueι_Y, ueι_P]
  have h := ufW_mul_ufY
  linear_combination -(algebraMap ℝ UfQ (1 / 2) * ufW * ufP ^ 3 * (ufW * ufY + 1)) * h

theorem ueEv_ueChi {ζ : ℝ} (hζ : ζ ≠ 0) : ueEv ζ hζ ueChi = unifChi ζ := by
  have hq := unifQ_pos ζ
  have hA : ∀ r, ueEv ζ hζ (algebraMap ℝ UfQ r) = r := fun r => by
    rw [← uf_mk_C, ueEv_mk]; simp
  simp only [ueChi, map_add, map_mul, map_sub, map_pow, hA]
  rw [unifChi, deriv_unifQ_eq hζ]
  simp [ueEv, ufY, ufP]
  field_simp
  ring

/-! ### The functions -/

/-- **`C_k(ζ)`** on `ℝ`: `A_k′ + ζB_k + χA_k`. -/
noncomputable def unifCc (k : ℕ) (ζ : ℝ) : ℝ :=
  deriv (unifAc k) ζ + ζ * unifBc k ζ + unifChi ζ * unifAc k ζ

/-- **`D_k(ζ)`** on `ℝ`: `D_0 = A_0`, `D_{k+1} = A_{k+1} + B_k′ + χB_k`. -/
noncomputable def unifDc : ℕ → ℝ → ℝ
  | 0 => unifAc 0
  | k + 1 => fun ζ => unifAc (k + 1) ζ + (deriv (unifBc k) ζ + unifChi ζ * unifBc k ζ)

/-- `A_n′ + χA_n` (the remainder of the `Ai` coefficient). -/
noncomputable def unifEc (n : ℕ) (ζ : ℝ) : ℝ := deriv (unifAc n) ζ + unifChi ζ * unifAc n ζ

theorem contDiff_unifCc (k : ℕ) : ContDiff ℝ ∞ (unifCc k) :=
  ((contDiff_deriv_of (contDiff_unifAc k)).add (contDiff_id.mul (contDiff_unifBc k))).add
    (contDiff_unifChi.mul (contDiff_unifAc k))

theorem contDiff_unifDc (k : ℕ) : ContDiff ℝ ∞ (unifDc k) := by
  cases k with
  | zero => exact contDiff_unifAc 0
  | succ k =>
    exact (contDiff_unifAc (k + 1)).add ((contDiff_deriv_of (contDiff_unifBc k)).add
      (contDiff_unifChi.mul (contDiff_unifBc k)))

theorem contDiff_unifEc (n : ℕ) : ContDiff ℝ ∞ (unifEc n) :=
  (contDiff_deriv_of (contDiff_unifAc n)).add (contDiff_unifChi.mul (contDiff_unifAc n))

/-! ### Even-ring representatives -/

noncomputable def ueC (k : ℕ) : UfQ := ueD (ueA k) + ufW * ueB k + ueChi * ueA k

noncomputable def ueDs : ℕ → UfQ
  | 0 => ueA 0
  | k + 1 => ueA (k + 1) + (ueD (ueB k) + ueChi * ueB k)

noncomputable def ueE (n : ℕ) : UfQ := ueD (ueA n) + ueChi * ueA n

/-- `A_n′ + χA_n` in `Q`. -/
noncomputable def ufE (n : ℕ) : UfQ := ufD (ufAk n) + ufChi * ufAk n

theorem ueι_ueC (k : ℕ) : ueι (ueC k) = ufCk k := by
  rw [ufCk_eq, ueC, map_add, map_add, map_mul, map_mul, ← ufD_ueι, ueι_ueA, ueι_ueB, ueι_W,
    ueι_ueChi]

theorem ueι_ueDs (k : ℕ) : ueι (ueDs k) = ufDk k := by
  cases k with
  | zero => rw [ueDs, ufDk_zero, ueι_ueA]
  | succ k =>
    rw [ufDk_eq, ueDs, map_add, map_add, map_mul, ← ufD_ueι, ueι_ueA, ueι_ueB, ueι_ueChi]

theorem ueι_ueE (n : ℕ) : ueι (ueE n) = ufE n := by
  rw [ueE, ufE, map_add, map_mul, ← ufD_ueι, ueι_ueA, ueι_ueChi]

theorem ueFun_ueA_eq (k : ℕ) : ∀ ζ ≠ 0, ueFun (ueA k) ζ = unifAc k ζ := fun ζ hζ => by
  rw [unifAc_eq hζ]; rfl

theorem ueFun_ueB_eq (k : ℕ) : ∀ ζ ≠ 0, ueFun (ueB k) ζ = unifBc k ζ := fun ζ hζ => by
  rw [unifBc_eq hζ]; rfl

theorem unifCc_eq_ueEv (k : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) : unifCc k ζ = ueEv ζ hζ (ueC k) := by
  rw [unifCc, deriv_eq_ueFun (ueFun_ueA_eq k) hζ, ← ueFun_ueA_eq k ζ hζ,
    ← ueFun_ueB_eq k ζ hζ, ← ueEv_ueChi hζ, ueFun_eq hζ, ueFun_eq hζ, ueFun_eq hζ, ueC,
    map_add, map_add, map_mul, map_mul, ueEv_W]

theorem unifDc_eq_ueEv (k : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) : unifDc k ζ = ueEv ζ hζ (ueDs k) := by
  cases k with
  | zero => rw [unifDc, ueDs, ← ueFun_ueA_eq 0 ζ hζ, ueFun_eq hζ]
  | succ k =>
    simp only [unifDc]
    rw [deriv_eq_ueFun (ueFun_ueB_eq k) hζ, ← ueFun_ueA_eq (k + 1) ζ hζ,
      ← ueFun_ueB_eq k ζ hζ, ← ueEv_ueChi hζ, ueFun_eq hζ, ueFun_eq hζ, ueFun_eq hζ, ueDs,
      map_add, map_add, map_mul]

theorem unifEc_eq_ueEv (n : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) : unifEc n ζ = ueEv ζ hζ (ueE n) := by
  rw [unifEc, deriv_eq_ueFun (ueFun_ueA_eq n) hζ, ← ueFun_ueA_eq n ζ hζ, ← ueEv_ueChi hζ,
    ueFun_eq hζ, ueFun_eq hζ, ueE, map_add, map_mul]

/-! ### DLMF's formulas on both branches -/

theorem ufEvPos_W {ζ : ℝ} (hζ : 0 < ζ) : ufEvPos ζ hζ ufW = √ζ := by simp [ufEvPos, ufW]

theorem ufEvNeg_W {ζ : ℝ} (hζ : ζ < 0) : ufEvNeg ζ hζ ufW = -I * ((√(-ζ) : ℝ) : ℂ) := by
  simp [ufEvNeg, ufW]

/-- **DLMF 10.20.12, `0 < z < 1`**:
`C_k(ζ) = −ζ^{1/2} ∑_{j ≤ 2k+1} (3/2)ʲ v_j ζ^{−3j/2} V_{2k−j+1}((1 − z²)^{−1/2})`. -/
theorem unifCc_eq_pos (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifCc k ζ = -(ζ ^ (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * k + 2), (3 / 2) ^ j * airyV j *
      ζ ^ (-(3 * j : ℝ) / 2) * debyeV (2 * k + 1 - j) ((1 - unifZOf ζ ^ 2) ^ (-(1 / 2 : ℝ)))) := by
  rw [unifCc_eq_ueEv k hζ.ne', ← ufEvPos_ueι hζ, ueι_ueC, ufCk, map_neg, map_mul, map_sum,
    ufEvPos_W, Real.sqrt_eq_rpow]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvPos_algebraMap, map_pow, ufEvPos_Y,
    ringHom_aeval_real _ (ufEvPos_algebraMap hζ), ufEvPos_P, debyeV_eq_eval,
    unif_inv_sqrt_pow hζ, unif_inv_sqrt_eq (one_sub_sq_unifZOf_pos hζ)]
  push_cast; ring_nf

/-- **DLMF 10.20.12, `z > 1`** (`ζ^{1/2} → −i(−ζ)^{1/2}`, `ζ^{−3j/2} → i^{3j}(−ζ)^{−3j/2}`,
`(1 − z²)^{−1/2} → i(z² − 1)^{−1/2}`). -/
theorem unifCc_eq_neg (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    (unifCc k ζ : ℂ) = -((-I * ((-ζ) ^ (1 / 2 : ℝ) : ℝ)) *
      ∑ j ∈ Finset.range (2 * k + 2), ((3 / 2) ^ j * airyV j : ℝ) *
      (I ^ (3 * j) * ((-ζ) ^ (-(3 * j : ℝ) / 2) : ℝ)) *
      debyeVC (2 * k + 1 - j) (I * ((unifZOf ζ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) : ℝ))) := by
  rw [unifCc_eq_ueEv k hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueC, ufCk, map_neg, map_mul, map_sum,
    ufEvNeg_W, Real.sqrt_eq_rpow]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvNeg_algebraMap, map_pow, ufEvNeg_Y,
    ringHom_aeval_complex _ (ufEvNeg_algebraMap hζ), ufEvNeg_P, debyeVC,
    unif_inv_sqrt_eq (sq_unifZOf_sub_one_pos hζ), mul_pow, ← Complex.ofReal_pow,
    unif_inv_sqrt_pow (neg_pos.2 hζ)]
  push_cast; ring

/-- **DLMF 10.20.13, `0 < z < 1`**:
`D_k(ζ) = ∑_{j ≤ 2k} (3/2)ʲ u_j ζ^{−3j/2} V_{2k−j}((1 − z²)^{−1/2})`. -/
theorem unifDc_eq_pos (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifDc k ζ = ∑ j ∈ Finset.range (2 * k + 1), (3 / 2) ^ j * airyU j * ζ ^ (-(3 * j : ℝ) / 2) *
      debyeV (2 * k - j) ((1 - unifZOf ζ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  rw [unifDc_eq_ueEv k hζ.ne', ← ufEvPos_ueι hζ, ueι_ueDs, ufDk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvPos_algebraMap, map_pow, ufEvPos_Y,
    ringHom_aeval_real _ (ufEvPos_algebraMap hζ), ufEvPos_P, debyeV_eq_eval,
    unif_inv_sqrt_pow hζ, unif_inv_sqrt_eq (one_sub_sq_unifZOf_pos hζ)]
  push_cast; ring_nf

/-- **DLMF 10.20.13, `z > 1`**. -/
theorem unifDc_eq_neg (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    (unifDc k ζ : ℂ) = ∑ j ∈ Finset.range (2 * k + 1), ((3 / 2) ^ j * airyU j : ℝ) *
      (I ^ (3 * j) * ((-ζ) ^ (-(3 * j : ℝ) / 2) : ℝ)) *
      debyeVC (2 * k - j) (I * ((unifZOf ζ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) : ℝ)) := by
  rw [unifDc_eq_ueEv k hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueDs, ufDk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, ufEvNeg_algebraMap, map_pow, ufEvNeg_Y,
    ringHom_aeval_complex _ (ufEvNeg_algebraMap hζ), ufEvNeg_P, debyeVC,
    unif_inv_sqrt_eq (sq_unifZOf_sub_one_pos hζ), mul_pow, ← Complex.ofReal_pow,
    unif_inv_sqrt_pow (neg_pos.2 hζ)]
  push_cast; ring

/-! ### Growth -/

/-- A continuous function given by a polynomial of weight `K` at both ends is
`O((1 + |ζ|^{1/2})^K)`. -/
theorem bound_of_wt {K : ℕ} {f : UfPoly} (hneg : UfWt (-3) K f) (hpos : UfWt 0 K (ufPi f))
    {G : ℝ → ℝ} (hG : Continuous G) (hGp : ∀ ζ, 0 < ζ → G ζ = MvPolynomial.eval (ptPos ζ) f)
    (hGn : ∀ ζ, ζ < 0 → (G ζ : ℂ) = MvPolynomial.aeval (ptNeg ζ) f) :
    ∃ C : ℝ, ∀ ζ, |G ζ| ≤ C * (1 + √|ζ|) ^ K := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le hneg
  obtain ⟨C₂, h₂⟩ := abs_eval_ptPos_le hpos
  obtain ⟨C₃, h₃⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨|C₁| + 2 * |C₂| + |C₃|, fun ζ => ?_⟩
  have h1K : 1 ≤ (1 + √|ζ|) ^ K := one_le_pow₀ (by linarith [Real.sqrt_nonneg |ζ|])
  have hP : 0 ≤ (1 + √|ζ|) ^ K := by positivity
  have hb : ∀ c : ℝ, 0 ≤ |c| * (1 + √|ζ|) ^ K := fun c => by positivity
  rcases le_or_gt ζ (-1) with h | h
  · have := h₁ ζ h
    rw [← hGn ζ (by linarith), Complex.norm_real, Real.norm_eq_abs, zpow_natCast] at this
    have hs : √(-ζ) ^ K ≤ (1 + √|ζ|) ^ K := by
      rw [abs_of_neg (by linarith)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
    calc |G ζ| ≤ C₁ * √(-ζ) ^ K := this
      _ ≤ |C₁| * (1 + √|ζ|) ^ K :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
      _ ≤ _ := by nlinarith [hb C₂, hb C₃]
  rcases le_or_gt ζ 4 with h' | h'
  · have := h₃ ζ ⟨h.le, h'⟩
    rw [Real.norm_eq_abs] at this
    calc |G ζ| ≤ C₃ := this
      _ ≤ |C₃| * (1 + √|ζ|) ^ K := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1K)
      _ ≤ _ := by nlinarith [hb C₁, hb C₂]
  · have := h₂ ζ h'.le
    rw [← hGp ζ (by linarith), zpow_natCast] at this
    have hs2 : 2 ≤ √ζ := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h'.le
    have hz : |ζ| = ζ := abs_of_pos (by linarith)
    have e1 : √ζ ^ K ≤ (1 + √|ζ|) ^ K := by
      rw [hz]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
    have e2 : √ζ ^ (-4 : ℤ) ≤ (1 + √|ζ|) ^ K := by
      refine le_trans ?_ h1K
      rw [zpow_neg, inv_le_one₀ (by positivity)]
      exact one_le_zpow₀ (by linarith) (by norm_num)
    have e3 : 0 ≤ √ζ ^ (-4 : ℤ) := by positivity
    calc |G ζ| ≤ C₂ * (√ζ ^ K + √ζ ^ (-4 : ℤ)) := this
      _ ≤ |C₂| * (√ζ ^ K + √ζ ^ (-4 : ℤ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₂| * (2 * (1 + √|ζ|) ^ K) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ _ := by nlinarith [hb C₁, hb C₃]

/-- `χ` as a polynomial in `(w, y, p)`. -/
noncomputable def ufChiPoly : UfPoly :=
  C (1 / 4) * X 1 ^ 2 + C (1 / 2) * (X 0 * X 2 * (1 - X 2 ^ 2))

noncomputable def ufCkPoly (k : ℕ) : UfPoly :=
  ufDpoly (ufAkPoly k) + X 0 ^ 2 * ufBkPoly k + ufChiPoly * ufAkPoly k

noncomputable def ufDsPoly : ℕ → UfPoly
  | 0 => ufAkPoly 0
  | k + 1 => ufAkPoly (k + 1) + (ufDpoly (ufBkPoly k) + ufChiPoly * ufBkPoly k)

noncomputable def ufEPoly (n : ℕ) : UfPoly := ufDpoly (ufAkPoly n) + ufChiPoly * ufAkPoly n

theorem mk_ufChiPoly : Ideal.Quotient.mk _ ufChiPoly = ufChi := by
  simp only [ufChiPoly, ufChi, map_add, map_mul, map_pow, map_sub, map_one, uf_mk_C]; rfl

theorem mk_ufCkPoly (k : ℕ) : Ideal.Quotient.mk _ (ufCkPoly k) = ufCk k := by
  rw [ufCk_eq]
  simp only [ufCkPoly, map_add, map_mul, map_pow, ← ufD_mk, mk_ufAkPoly, mk_ufBkPoly,
    mk_ufChiPoly]
  rfl

theorem mk_ufDsPoly (k : ℕ) : Ideal.Quotient.mk _ (ufDsPoly k) = ufDk k := by
  cases k with
  | zero => rw [ufDsPoly, mk_ufAkPoly, ufDk_zero]
  | succ k =>
    simp only [ufDsPoly, map_add, map_mul, ← ufD_mk, mk_ufAkPoly, mk_ufBkPoly, mk_ufChiPoly]
    rw [ufDk_eq]

theorem mk_ufEPoly (n : ℕ) : Ideal.Quotient.mk _ (ufEPoly n) = ufE n := by
  simp only [ufEPoly, ufE, map_add, map_mul, ← ufD_mk, mk_ufAkPoly, mk_ufChiPoly]

theorem UfWt.chiPoly_neg : UfWt (-3) (-2) ufChiPoly := by
  unfold ufChiPoly
  refine (((UfWt.X1.pow 2).C_mul _).mono (by norm_num)).add ?_
  refine (((UfWt.X0.mul UfWt.X2).mul (UfWt.one'.sub ((UfWt.X2.pow 2).mono (L := 0)
    (by norm_num)))).C_mul _).mono (by norm_num)

theorem ufPi_ufChiPoly : ufPi ufChiPoly = C (1 / 4) * X 1 ^ 2 := by
  simp [ufPi, ufChiPoly]

theorem UfWt.chiPoly_pos : UfWt 0 (-2) (ufPi ufChiPoly) := by
  rw [ufPi_ufChiPoly]; exact ((UfWt.X1.pow 2).C_mul _).mono (by norm_num)

theorem UfWt.bkPoly_pos (k : ℕ) : UfWt 0 (-1) (ufBkPoly k) := by
  unfold ufBkPoly
  refine UfWt.neg ((UfWt.X1 (c := 0)).mul (UfWt.sum (K := 0) _ fun j _ => ?_) |>.mono (by norm_num))
  have hj : UfWt 0 0 (X 1 ^ (3 * j) : UfPoly) :=
    ((UfWt.X1 (c := 0)).pow (3 * j)).mono (by push_cast; nlinarith [j.cast_nonneg (α := ℤ)])
  exact (hj.C_mul _).mul (UfWt.aeval_X2 le_rfl _) |>.mono (by norm_num)

theorem UfWt.ckPoly_neg (k : ℕ) : UfWt (-3) 1 (ufCkPoly k) := by
  unfold ufCkPoly
  refine ((((UfWt.akPoly (by norm_num) k).dpoly).mono (by norm_num)).add
    (((UfWt.X0.pow 2).mul (UfWt.bkPoly_neg k)).mono (by norm_num))).add
    ((UfWt.chiPoly_neg.mul (UfWt.akPoly (by norm_num) k)).mono (by norm_num))

theorem UfWt.ckPoly_pos (k : ℕ) : UfWt 0 1 (ufPi (ufCkPoly k)) := by
  unfold ufCkPoly
  rw [map_add, map_add, map_mul, map_mul, map_pow, ufPi_ufDpoly]
  have hX : UfWt 0 2 (ufPi (X 0) ^ 2) := by
    have := (UfWt.X0 (c := 0)).pow 2
    simpa [ufPi] using this
  refine ((((UfWt.akPoly le_rfl k).pi.d0).mono (by norm_num)).add
    ((hX.mul (UfWt.bkPoly_pos k).pi).mono (by norm_num))).add
    ((UfWt.chiPoly_pos.mul (UfWt.akPoly le_rfl k).pi).mono (by norm_num))

theorem UfWt.dsPoly_neg (k : ℕ) : UfWt (-3) 0 (ufDsPoly k) := by
  cases k with
  | zero => exact UfWt.akPoly (by norm_num) 0
  | succ k =>
    exact (UfWt.akPoly (by norm_num) (k + 1)).add
      ((((UfWt.bkPoly_neg k).dpoly).mono (by norm_num)).add
        ((UfWt.chiPoly_neg.mul (UfWt.bkPoly_neg k)).mono (by norm_num)))

theorem UfWt.dsPoly_pos (k : ℕ) : UfWt 0 0 (ufPi (ufDsPoly k)) := by
  cases k with
  | zero => exact (UfWt.akPoly le_rfl 0).pi
  | succ k =>
    simp only [ufDsPoly, map_add, map_mul, ufPi_ufDpoly]
    exact (UfWt.akPoly le_rfl (k + 1)).pi.add ((((UfWt.bkPoly_pos k).pi.d0).mono (by norm_num)).add
      ((UfWt.chiPoly_pos.mul (UfWt.bkPoly_pos k).pi).mono (by norm_num)))

theorem UfWt.ePoly_neg (n : ℕ) : UfWt (-3) 0 (ufEPoly n) :=
  (((UfWt.akPoly (by norm_num) n).dpoly).mono (by norm_num)).add
    ((UfWt.chiPoly_neg.mul (UfWt.akPoly (by norm_num) n)).mono (by norm_num))

theorem UfWt.ePoly_pos (n : ℕ) : UfWt 0 0 (ufPi (ufEPoly n)) := by
  simp only [ufEPoly, map_add, map_mul, ufPi_ufDpoly]
  exact (((UfWt.akPoly le_rfl n).pi.d0).mono (by norm_num)).add
    ((UfWt.chiPoly_pos.mul (UfWt.akPoly le_rfl n).pi).mono (by norm_num))

theorem UfWt.chi_neg0 : UfWt (-3) 0 ufChiPoly := UfWt.chiPoly_neg.mono (by norm_num)
theorem UfWt.chi_pos0 : UfWt 0 0 (ufPi ufChiPoly) := UfWt.chiPoly_pos.mono (by norm_num)

/-- **`|C_k(ζ)| ≤ K(1 + |ζ|^{1/2})`.** -/
theorem unifCc_bound (k : ℕ) : ∃ K : ℝ, ∀ ζ, |unifCc k ζ| ≤ K * (1 + √|ζ|) := by
  obtain ⟨K, hK⟩ := bound_of_wt (K := 1) (UfWt.ckPoly_neg k) (UfWt.ckPoly_pos k)
    (contDiff_unifCc k).continuous
    (fun ζ hζ => by rw [unifCc_eq_ueEv k hζ.ne', ← ufEvPos_ueι hζ, ueι_ueC, ← mk_ufCkPoly]; rfl)
    (fun ζ hζ => by rw [unifCc_eq_ueEv k hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueC, ← mk_ufCkPoly]; rfl)
  exact ⟨K, fun ζ => (hK ζ).trans_eq (by ring)⟩

/-- **`D_k` is bounded on `ℝ`.** -/
theorem unifDc_bound (k : ℕ) : ∃ K : ℝ, ∀ ζ, |unifDc k ζ| ≤ K := by
  obtain ⟨K, hK⟩ := bound_of_wt (K := 0) (UfWt.dsPoly_neg k) (UfWt.dsPoly_pos k)
    (contDiff_unifDc k).continuous
    (fun ζ hζ => by rw [unifDc_eq_ueEv k hζ.ne', ← ufEvPos_ueι hζ, ueι_ueDs, ← mk_ufDsPoly]; rfl)
    (fun ζ hζ => by rw [unifDc_eq_ueEv k hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueDs, ← mk_ufDsPoly]; rfl)
  exact ⟨K, fun ζ => (hK ζ).trans_eq (by ring)⟩

/-- **`A_n′ + χA_n` is bounded on `ℝ`.** -/
theorem unifEc_bound (n : ℕ) : ∃ K : ℝ, ∀ ζ, |unifEc n ζ| ≤ K := by
  obtain ⟨K, hK⟩ := bound_of_wt (K := 0) (UfWt.ePoly_neg n) (UfWt.ePoly_pos n)
    (contDiff_unifEc n).continuous
    (fun ζ hζ => by rw [unifEc_eq_ueEv n hζ.ne', ← ufEvPos_ueι hζ, ueι_ueE, ← mk_ufEPoly]; rfl)
    (fun ζ hζ => by rw [unifEc_eq_ueEv n hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueE, ← mk_ufEPoly]; rfl)
  exact ⟨K, fun ζ => (hK ζ).trans_eq (by ring)⟩

/-- **`χ` is bounded on `ℝ`.** -/
theorem unifChi_bound : ∃ K : ℝ, ∀ ζ, |unifChi ζ| ≤ K := by
  obtain ⟨K, hK⟩ := bound_of_wt (K := 0) UfWt.chi_neg0 UfWt.chi_pos0 contDiff_unifChi.continuous
    (fun ζ hζ => by
      rw [← ueEv_ueChi hζ.ne', ← ufEvPos_ueι hζ, ueι_ueChi, ← mk_ufChiPoly]; rfl)
    (fun ζ hζ => by
      rw [← ueEv_ueChi hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueChi, ← mk_ufChiPoly]; rfl)
  exact ⟨K, fun ζ => (hK ζ).trans_eq (by ring)⟩

end Azurite.DLMF
