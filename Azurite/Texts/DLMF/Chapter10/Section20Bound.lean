/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Decay

@[expose] public section

/-!
# `A_k(ζ)` and `B_k(ζ)` are bounded on `ℝ`

In `y = ζ^{−1/2}` and `p = (1 − z²)^{−1/2}`, `A_k` and `B_k` (10.20.10–11) are polynomials without
`ζ^{1/2}`; they stay bounded as `ζ → ±∞` (weight `≤ 0` in `UfWt`) and are continuous in between.
-/

open MvPolynomial Set

namespace Azurite.DLMF

/-- `B_k` as a polynomial in `(w, y, p)`. -/
noncomputable def ufBkPoly (k : ℕ) : UfPoly :=
  -(X 1 * ∑ j ∈ Finset.range (2 * k + 2), C ((3 / 2) ^ j * airyU j) * X 1 ^ (3 * j) *
    Polynomial.aeval (X 2 : UfPoly) (debyeUPoly (2 * k + 1 - j)))

theorem mk_ufBkPoly (k : ℕ) : Ideal.Quotient.mk _ (ufBkPoly k) = ufBk k := by
  simp only [ufBkPoly, ufBk, map_neg, map_mul, map_sum, map_pow, uf_mk_C]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mk_aeval_X2]; rfl

theorem UfWt.bkPoly {c : ℤ} (hc : c ≤ 0) (k : ℕ) : UfWt c 0 (ufBkPoly k) := by
  unfold ufBkPoly
  refine UfWt.neg ((UfWt.X1 (c := c)).mul (UfWt.sum _ fun j _ => ((((UfWt.X1 (c := c)).pow
    (3 * j)).mono (L := 0) (by push_cast; nlinarith [j.cast_nonneg (α := ℤ)])).C_mul _).mul
      (UfWt.aeval_X2 hc _) |>.mono (L := 0) (by norm_num)) |>.mono (by norm_num))

/-- A continuous function given by a weight-`0` polynomial on both sides of `0` is bounded. -/
theorem bounded_of_wt {f : UfPoly} (hneg : UfWt (-3) 0 f) (hpos : UfWt 0 0 f) {G : ℝ → ℝ}
    (hG : Continuous G) (hGp : ∀ ζ, 0 < ζ → G ζ = MvPolynomial.eval (ptPos ζ) f)
    (hGn : ∀ ζ, ζ < 0 → (G ζ : ℂ) = MvPolynomial.aeval (ptNeg ζ) f) :
    ∃ C : ℝ, ∀ ζ, |G ζ| ≤ C := by
  obtain ⟨C₁, h₁⟩ := norm_aeval_ptNeg_le hneg
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hG.continuousOn
  set C₃ := ∑ d ∈ f.support, |f.coeff d| * 2 ^ d 2
  refine ⟨max (max C₁ C₂) C₃, fun ζ => ?_⟩
  rcases le_or_gt ζ (-1) with h | h
  · have := h₁ ζ h
    rw [zpow_zero, mul_one, ← hGn ζ (by linarith), Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  rcases le_or_gt ζ 4 with h' | h'
  · have := h₂ ζ ⟨h.le, h'⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hs : 1 ≤ √ζ := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    obtain ⟨hp1, hp2, -⟩ := ptPos_two_bounds h'.le
    have := abs_eval_le_of_wt0 hpos hs (x := ptPos ζ) rfl rfl
      (by rw [abs_of_nonneg (by linarith)]; exact hp2)
    rw [zpow_zero, mul_one, ← hGp ζ (by linarith)] at this
    exact this.trans (le_max_right _ _)

theorem unifAc_eq_pos' (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifAc k ζ = MvPolynomial.eval (ptPos ζ) (ufAkPoly k) := by
  rw [unifAc_eq hζ.ne', unifA, ueFun_eq hζ.ne', ← ufEvPos_ueι hζ, ueι_ueA, ← mk_ufAkPoly,
    ufEvPos_mk]

theorem unifAc_eq_neg' (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    (unifAc k ζ : ℂ) = MvPolynomial.aeval (ptNeg ζ) (ufAkPoly k) := by
  rw [unifAc_eq hζ.ne, unifA, ueFun_eq hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueA, ← mk_ufAkPoly,
    ufEvNeg_mk]

theorem unifBc_eq_pos' (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    unifBc k ζ = MvPolynomial.eval (ptPos ζ) (ufBkPoly k) := by
  rw [unifBc_eq hζ.ne', unifB, ueFun_eq hζ.ne', ← ufEvPos_ueι hζ, ueι_ueB, ← mk_ufBkPoly,
    ufEvPos_mk]

theorem unifBc_eq_neg' (k : ℕ) {ζ : ℝ} (hζ : ζ < 0) :
    (unifBc k ζ : ℂ) = MvPolynomial.aeval (ptNeg ζ) (ufBkPoly k) := by
  rw [unifBc_eq hζ.ne, unifB, ueFun_eq hζ.ne, ← ufEvNeg_ueι hζ, ueι_ueB, ← mk_ufBkPoly,
    ufEvNeg_mk]

/-- **`A_k(ζ)` is bounded on `ℝ`.** -/
theorem unifAc_bounded (k : ℕ) : ∃ C : ℝ, ∀ ζ, |unifAc k ζ| ≤ C :=
  bounded_of_wt (UfWt.akPoly (by norm_num) k) (UfWt.akPoly le_rfl k)
    (contDiff_unifAc k).continuous (fun _ h => unifAc_eq_pos' k h) fun _ h => unifAc_eq_neg' k h

/-- **`B_k(ζ)` is bounded on `ℝ`.** -/
theorem unifBc_bounded (k : ℕ) : ∃ C : ℝ, ∀ ζ, |unifBc k ζ| ≤ C :=
  bounded_of_wt (UfWt.bkPoly (by norm_num) k) (UfWt.bkPoly le_rfl k)
    (contDiff_unifBc k).continuous (fun _ h => unifBc_eq_pos' k h) fun _ h => unifBc_eq_neg' k h

end Azurite.DLMF
