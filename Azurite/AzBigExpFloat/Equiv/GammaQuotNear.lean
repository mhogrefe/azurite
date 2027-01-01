/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section4Zeros
public import Azurite.Texts.DLMF.Chapter5.Section6

@[expose] public section

/-!
# `Γ(x + y)/Γ(x)` near `x^y`, near `1`, and near `x/(x + y)`

The estimates behind the paths of `AzBigExpFloat/GenPochhammerNear.lean`, from the mean value theorem
for `ln |Γ|` (`log_gamma_mvt`) and the monotonicity of `ψ`:

* `gamma_quot_huge`: for `0 < 2|y| ≤ x`, `Γ(x + y)/Γ(x) = x^y F` with
  `|ln F| ≤ 2|y|(|y| + 1)/x`, and `F < 1` exactly for `0 < y < 1`;
* `gamma_quot_tiny_y`: for `x`, `x + y` in an interval without poles on which `l ≤ ψ ≤ u`,
  `Γ(x + y)/Γ(x) = e^(yθ)` with `l ≤ θ ≤ u`;
* `gamma_quot_tiny`: for `|x|, |x + y| ≤ 1/16`, `Γ(x + y)/Γ(x) = x/(x + y) · e^(−qy)` with
  `1/8 ≤ q ≤ 15/16`.
-/

namespace Azurite.AzBigExpFloat

open Set
open Azurite.DLMF (psiR)

/-- **Mean value theorem for `ln |Γ|`** on an interval without poles. -/
theorem log_gamma_mvt {u v : ℝ} (huv : u < v) (hnp : ∀ t ∈ Icc u v, ∀ m : ℕ, t ≠ -m) :
    ∃ ξ ∈ Ioo u v, Real.log (Real.Gamma v) - Real.log (Real.Gamma u) = psiR ξ * (v - u) := by
  have hd : ∀ t ∈ Icc u v, HasDerivAt (fun t => Real.log (Real.Gamma t)) (psiR t) t := fun t ht => by
    have hG : Real.Gamma t ≠ 0 := Real.Gamma_ne_zero (hnp t ht)
    have h := (DLMF.hasDerivAt_Gamma_real (DLMF.ofReal_not_mem_gammaPoles (hnp t ht))).log hG
    rwa [mul_div_cancel_left₀ _ hG] at h
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.Gamma t)) psiR huv
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have : v - u ≠ 0 := by linarith
  exact ⟨ξ, hξ, by rw [hξe]; field_simp⟩

theorem pos_ne_neg_nat {t : ℝ} (ht : 0 < t) (m : ℕ) : t ≠ -m := fun h => by
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- `ln t − 1/t ≤ ψ(t) ≤ ln t`. -/
theorem psiR_log_bounds {t : ℝ} (ht : 0 < t) : Real.log t - 1 / t ≤ psiR t ∧ psiR t ≤ Real.log t := by
  have key {t : ℝ} (ht : 0 < t) : ∃ ξ ∈ Ioo t (t + 1), Real.log t = psiR ξ := by
    obtain ⟨ξ, hξ, e⟩ := log_gamma_mvt (show t < t + 1 by linarith) fun s hs => pos_ne_neg_nat (by linarith [hs.1])
    rw [Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_sub_cancel_left,
      add_sub_cancel_right, mul_one] at e
    exact ⟨ξ, hξ, e⟩
  obtain ⟨ξ, hξ, e⟩ := key ht
  have hm := DLMF.psiR_mono
  constructor
  · have h1 := hm (mem_Ioi.mpr (show 0 < ξ by linarith [hξ.1])) (mem_Ioi.mpr (show 0 < t + 1 by linarith)) hξ.2.le
    rw [DLMF.psiR_add_one (pos_ne_neg_nat ht)] at h1
    linarith
  · rw [e]; exact hm (mem_Ioi.mpr ht) (mem_Ioi.mpr (by linarith [hξ.1])) hξ.1.le

/-- **A huge `x`.** -/
theorem gamma_quot_huge {x y : ℝ} (hx : 0 < x) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : 2 * |y| ≤ x) :
    ∃ η : ℝ, Real.Gamma (x + y) / Real.Gamma x = x ^ y * Real.exp η ∧ |η| ≤ 2 * |y| * (|y| + 1) / x ∧
      (if y < 0 ∨ 1 < y then 0 < η else η < 0) := by
  have hya : 0 < |y| := abs_pos.mpr hy0
  obtain ⟨yl, yu⟩ := abs_le.mp (le_refl |y|)
  have hs : 0 < x + y := by linarith
  have hGx := Real.Gamma_pos_of_pos hx
  have hGs := Real.Gamma_pos_of_pos hs
  -- `ln Γ(x + y) − ln Γ(x) = y ψ(ξ)`
  obtain ⟨ξ, hξ1, hξ2, hξ⟩ : ∃ ξ : ℝ, x - |y| < ξ ∧ ξ < x + |y| ∧ Real.log (Real.Gamma (x + y)) - Real.log (Real.Gamma x) = y * psiR ξ := by
    rcases lt_or_gt_of_ne hy0 with h | h
    · obtain ⟨ξ, hξ, e⟩ := log_gamma_mvt (show x + y < x by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
      exact ⟨ξ, by rw [abs_of_neg h]; linarith [hξ.1], by linarith [hξ.2], by linear_combination -e⟩
    · obtain ⟨ξ, hξ, e⟩ := log_gamma_mvt (show x < x + y by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
      exact ⟨ξ, by linarith [hξ.1], by rw [abs_of_pos h]; exact hξ.2, by linear_combination e⟩
  have hξ0 : x / 2 < ξ := by linarith
  have hξp : 0 < ξ := by linarith
  refine ⟨y * (psiR ξ - Real.log x), ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hx, ← Real.exp_add, show Real.log x * y + y * (psiR ξ - Real.log x) = y * psiR ξ by ring,
      ← hξ, Real.exp_sub, Real.exp_log hGs, Real.exp_log hGx]
  · rw [abs_mul, mul_assoc, mul_div_assoc, mul_div_assoc, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hya.le
    obtain ⟨b1, b2⟩ := psiR_log_bounds hξp
    have c1 : Real.log ξ - Real.log x ≤ |y| / x := by
      rw [← Real.log_div hξp.ne' hx.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hξp hx)).trans ?_
      rw [div_sub_one hx.ne']; gcongr; linarith
    have c2 : -(2 * |y| / x) ≤ Real.log ξ - Real.log x := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx hξp)
      rw [Real.log_div hx.ne' hξp.ne', div_sub_one hξp.ne'] at h1
      have h2 : (x - ξ) / ξ ≤ 2 * |y| / x := by
        rw [div_le_div_iff₀ hξp hx]; nlinarith
      linarith
    have c3 : 1 / ξ ≤ 2 / x := by rw [div_le_div_iff₀ hξp hx]; linarith
    have e1 : (|y| + 1) / x * 2 = 2 * |y| / x + 2 / x := by ring
    have e2 : 2 * |y| / x = |y| / x + |y| / x := by ring
    have e3 : 0 < |y| / x := by positivity
    have e4 : 0 < 2 / x := by positivity
    rw [e1, abs_le]; constructor <;> linarith
  · -- the side, by convexity
    have hG1 : Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
      rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' hGx.ne']
    have hm := DLMF.psiR_strictMonoOn_pos
    have e : y * (psiR ξ - Real.log x) = Real.log (Real.Gamma (x + y)) - Real.log (Real.Gamma x) - y * Real.log x := by rw [hξ]; ring
    rw [e]
    rcases lt_or_gt_of_ne hy0 with h | h
    · rw [ite_eq_left (Or.inl h)]
      -- `ψ(ξ₁) < ψ(ξ₂) = ln x`
      obtain ⟨ξ₁, h1, e1⟩ := log_gamma_mvt (show x + y < x by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
      obtain ⟨ξ₂, h2, e2⟩ := log_gamma_mvt (show x < x + 1 by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
      have := hm (mem_Ioi.mpr (by linarith [h1.1])) (mem_Ioi.mpr (by linarith [h2.1])) (h1.2.trans h2.1)
      rw [hG1] at e2
      nlinarith
    · rcases lt_or_gt_of_ne hy1 with h' | h'
      · rw [ite_eq_right (by push Not; exact ⟨h.le, h'.le⟩)]
        obtain ⟨ξ₁, h1, e1⟩ := log_gamma_mvt (show x < x + y by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
        obtain ⟨ξ₂, h2, e2⟩ := log_gamma_mvt (show x + y < x + 1 by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
        have := hm (mem_Ioi.mpr (by linarith [h1.1])) (mem_Ioi.mpr (by linarith [h2.1])) (h1.2.trans h2.1)
        rw [hG1] at e2
        nlinarith [mul_pos h (sub_pos.2 h')]
      · rw [ite_eq_left (Or.inr h')]
        obtain ⟨ξ₁, h1, e1⟩ := log_gamma_mvt (show x < x + 1 by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
        obtain ⟨ξ₂, h2, e2⟩ := log_gamma_mvt (show x + 1 < x + y by linarith) fun s hs' => pos_ne_neg_nat (by linarith [hs'.1])
        have := hm (mem_Ioi.mpr (by linarith [h1.1])) (mem_Ioi.mpr (by linarith [h2.1])) (h1.2.trans h2.1)
        rw [hG1] at e1 e2
        nlinarith

/-- `Γ` keeps its sign on an interval without poles. -/
theorem gamma_quot_pos {a b u v : ℝ} (hnp : ∀ t ∈ Icc a b, ∀ m : ℕ, t ≠ -m) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    0 < Real.Gamma v / Real.Gamma u := by
  have hne (t : ℝ) (ht : t ∈ Icc a b) : Real.Gamma t ≠ 0 := Real.Gamma_ne_zero (hnp t ht)
  have hc : ContinuousOn Real.Gamma (Icc a b) := fun t ht =>
    (DLMF.hasDerivAt_Gamma_real (DLMF.ofReal_not_mem_gammaPoles (hnp t ht))).continuousAt.continuousWithinAt
  by_contra hle
  have h0 : Real.Gamma v * Real.Gamma u ≤ 0 := by
    by_contra h; push Not at h
    exact hle (by rw [div_eq_mul_inv]; have := mul_pos h (inv_pos.mpr (sq_pos_of_ne_zero (hne u hu))); have h3 := hne u hu; field_simp at this ⊢; exact this)
  have hsub : uIcc u v ⊆ Icc a b := ordConnected_Icc.uIcc_subset hu hv
  have h0' : (0 : ℝ) ∈ uIcc (Real.Gamma u) (Real.Gamma v) := by
    rw [mem_uIcc]
    rcases le_total (Real.Gamma u) 0 with h | h
    · rcases le_total 0 (Real.Gamma v) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · have h1 := lt_of_le_of_ne h (hne u hu); have h2 := lt_of_le_of_ne h' (hne v hv); nlinarith
    · rcases le_total (Real.Gamma v) 0 with h' | h'
      · exact Or.inr ⟨h', h⟩
      · have h1 := lt_of_le_of_ne h (hne u hu).symm; have h2 := lt_of_le_of_ne h' (hne v hv).symm; nlinarith
  obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc (hc.mono hsub) h0'
  exact hne t (hsub ht) ht0

/-- **A tiny `y`.** -/
theorem gamma_quot_tiny_y {a b x y l u : ℝ} (hnp : ∀ t ∈ Icc a b, ∀ m : ℕ, t ≠ -m) (hx : x ∈ Icc a b)
    (hs : x + y ∈ Icc a b) (hψ : ∀ t ∈ Icc a b, l ≤ psiR t ∧ psiR t ≤ u) (hy0 : y ≠ 0) :
    ∃ θ : ℝ, Real.Gamma (x + y) / Real.Gamma x = Real.exp (y * θ) ∧ l ≤ θ ∧ θ ≤ u := by
  have hpos := gamma_quot_pos hnp hx hs
  have hnx : Real.Gamma x ≠ 0 := Real.Gamma_ne_zero (hnp x hx)
  have hns : Real.Gamma (x + y) ≠ 0 := Real.Gamma_ne_zero (hnp _ hs)
  have fin {ξ : ℝ} (hξ : ξ ∈ Icc a b) (e : Real.log (Real.Gamma (x + y)) - Real.log (Real.Gamma x) = y * psiR ξ) :
      ∃ θ : ℝ, Real.Gamma (x + y) / Real.Gamma x = Real.exp (y * θ) ∧ l ≤ θ ∧ θ ≤ u :=
    ⟨psiR ξ, by rw [← e, ← Real.log_div hns hnx, Real.exp_log hpos], hψ ξ hξ⟩
  rcases lt_or_gt_of_ne hy0 with h | h
  · obtain ⟨ξ, hξ, e⟩ := log_gamma_mvt (show x + y < x by linarith) fun s hs' => hnp s ⟨hs.1.trans hs'.1, hs'.2.trans hx.2⟩
    exact fin ⟨hs.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩ (by linear_combination -e)
  · obtain ⟨ξ, hξ, e⟩ := log_gamma_mvt (show x < x + y by linarith) fun s hs' => hnp s ⟨hx.1.trans hs'.1, hs'.2.trans hs.2⟩
    exact fin ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hs.2⟩ (by linear_combination e)

/-- `−15/16 ≤ ψ(t) ≤ −1/8` for `|t − 1| ≤ 1/16`. -/
theorem psiR_near_one {t : ℝ} (h1 : 15 / 16 ≤ t) (h2 : t ≤ 17 / 16) : -(15 / 16) ≤ psiR t ∧ psiR t ≤ -(1 / 8) := by
  have ht : 0 < t := by linarith
  have e := DLMF.psiR_add_one (pos_ne_neg_nat ht)
  obtain ⟨b1, b2⟩ := psiR_log_bounds (show 0 < t + 1 by linarith)
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hdiv : Real.log (t + 1) = Real.log 2 + Real.log ((t + 1) / 2) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
  have c1 := Real.log_le_sub_one_of_pos (show 0 < (t + 1) / 2 by positivity)
  have c2 := Real.one_sub_inv_le_log_of_pos (show 0 < (t + 1) / 2 by positivity)
  have d1 : 16 / 17 ≤ 1 / t := by rw [div_le_div_iff₀ (by norm_num) ht]; linarith
  have d2 : 1 / t ≤ 16 / 15 := by rw [div_le_div_iff₀ ht (by norm_num)]; linarith
  have d3 : 1 / (t + 1) ≤ 16 / 31 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have d4 : ((t + 1) / 2)⁻¹ ≤ 32 / 31 := by rw [inv_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  constructor <;> norm_num at l1 l2 ⊢ <;> linarith

/-- **Tiny `x` and `x + y`.** -/
theorem gamma_quot_tiny {x y : ℝ} (hx : |x| ≤ 1 / 16) (hs : |x + y| ≤ 1 / 16) (hx0 : x ≠ 0) (hs0 : x + y ≠ 0) (hy0 : y ≠ 0) :
    ∃ q : ℝ, Real.Gamma (x + y) / Real.Gamma x = x / (x + y) * Real.exp (-(q * y)) ∧ 1 / 8 ≤ q ∧ q ≤ 15 / 16 := by
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  obtain ⟨θ, e, t1, t2⟩ := gamma_quot_tiny_y (a := 15 / 16) (b := 17 / 16) (x := x + 1) (y := y) (l := -(15 / 16)) (u := -(1 / 8))
    (fun t ht => pos_ne_neg_nat (by linarith [ht.1])) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (fun t ht => psiR_near_one ht.1 ht.2) hy0
  rw [show x + 1 + y = x + y + 1 by ring, Real.Gamma_add_one hs0, Real.Gamma_add_one hx0] at e
  have hGx : Real.Gamma x ≠ 0 := by
    intro h; rw [h, mul_zero, div_zero] at e; exact (Real.exp_pos _).ne e
  refine ⟨-θ, ?_, by linarith, by linarith⟩
  rw [show -(-θ * y) = y * θ by ring, ← e]
  field_simp

end Azurite.AzBigExpFloat
