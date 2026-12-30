/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11EndRays

@[expose] public section

/-!
# §8.11(iii): `Γ(a, λa)`, `λ > 1`, for `|ph a| ≤ 3π/2 − δ` (8.11.7)

Across `ph a = π`, 8.19.18 gives, for `−2π < ℑw < 0` and `a = e^w`,

`lamK(w + 2πi) = lamK(w) − √(2π) e^{a(λ − 1 − ln λ)} e^{−w/2} / Γ*(−a)` (`lamK_add_two_pi_I`).

For `−π ≤ ℑw ≤ −π/2 − δ`, `ℜa ≤ −|a| sin δ` and `|1/Γ*(−a)| ≤ 1`, so the last term is
exponentially small (`λ − 1 − ln λ > 0`), and `lamK_bound` extends to `π ≤ |ℑw| ≤ 3π/2 − δ`
(`lamK_bound_ext`). **DLMF 8.11.7**: `dlmf_8_11_7_sector`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-- **Across `ph a = π`.** -/
theorem lamK_add_two_pi_I (l : ℝ) {w : ℂ} (h1 : -(2 * π) < w.im) (h2 : w.im < 0) :
    lamK l (w + 2 * π * I) = lamK l w - (Real.sqrt (2 * π) : ℂ) *
      cexp (cexp w * (l - 1 - Real.log l)) * cexp (-(w / 2)) * (scaledGamma (-cexp w))⁻¹ := by
  have hexp : cexp (w + 2 * π * I) = cexp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hC := eiC_eq (1 - cexp w) (w + Real.log l)
  rw [eiC_eq_connConst, connConst] at hC
  have hma : -cexp w = cexp (w + π * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hlog : Complex.log (-cexp w) = w + π * I := by
    rw [hma]; exact Complex.log_exp (by simp; linarith) (by simp; linarith)
  have hne : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  have hsq : ((Real.sqrt (2 * π) : ℝ) : ℂ) * (Real.sqrt (2 * π) : ℝ) = 2 * π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hsg : (scaledGamma (-cexp w))⁻¹ = (Real.sqrt (2 * π) : ℂ) * cexp (cexp w) *
      cexp ((w + π * I) * (-cexp w - 1 / 2)) * (Gamma (-cexp w))⁻¹ := by
    rw [scaledGamma, inv_div, cpow_def_of_ne_zero hne, hlog, neg_neg, div_eq_mul_inv]
  have hG1 : (Gamma (1 - cexp w))⁻¹ = cexp (-(w + π * I)) * (Gamma (-cexp w))⁻¹ := by
    rw [show (1 : ℂ) - cexp w = -cexp w + 1 by ring, Complex.Gamma_add_one _ hne, mul_inv,
      Complex.exp_neg, ← hma]
  rw [lamK, lamK, hexp, hsg]
  simp only [incGammaUpperW]
  have e1 : cexp (-(cexp w * (w + 2 * π * I + Real.log l))) =
      cexp (2 * π * I * (1 - cexp w)) * cexp (-(cexp w * (w + Real.log l))) := by
    rw [← Complex.exp_add, show -(cexp w * (w + 2 * π * I + Real.log l)) =
      (2 * π * I * (1 - cexp w) + -(cexp w * (w + Real.log l))) + -(2 * π * I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have e2 : cexp (cexp w * (l - 1 - Real.log l)) * cexp (-(w / 2)) * cexp (cexp w) *
      cexp ((w + π * I) * (-cexp w - 1 / 2)) =
      cexp (π * I * (1 - cexp w)) * cexp (-(w + π * I)) *
        cexp (-(cexp w * (w + Real.log l))) * cexp (l * cexp w) * -I := by
    rw [← cexp_neg_half_pi_I, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  rw [show w + 2 * π * I + (Real.log l : ℂ) = w + Real.log l + 2 * π * I by ring] at *
  rw [show w + (Real.log l : ℂ) + 2 * π * I = w + 2 * π * I + Real.log l by ring] at e1
  rw [show cexp (-(cexp w * (w + Real.log l + 2 * π * I))) =
    cexp (-(cexp w * (w + 2 * π * I + Real.log l))) by congr 2; ring, e1]
  rw [div_eq_mul_inv, hG1] at hC
  generalize eiP (1 - cexp w) (w + Real.log l + 2 * π * I) = X at *
  generalize eiP (1 - cexp w) (w + Real.log l) = Y at *
  generalize (Gamma (-cexp w))⁻¹ = g at *
  generalize cexp (2 * π * I * (1 - cexp w)) = E2 at *
  linear_combination (cexp (-(cexp w * (w + Real.log l))) * cexp (l * cexp w)) * hC +
    (g * cexp (cexp w * (l - 1 - Real.log l)) * cexp (-(w / 2)) * cexp (cexp w) *
      cexp ((w + π * I) * (-cexp w - 1 / 2))) * hsq + (2 * π * g) * e2

theorem exp_neg_mul_le_pow {c : ℝ} (hc : 0 < c) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Real.exp (-(c * y)) ≤ (n.factorial : ℝ) / c ^ n / y ^ n := by
  have h := Real.pow_div_factorial_le_exp (c * y) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg, div_div, ← mul_pow, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  exact h

theorem endSum_add_two_pi_I {l : ℝ} (hl : 1 < l) (N : ℕ) (w : ℂ) :
    endSum hl N (w + 2 * π * I) = endSum hl N w := by
  unfold endSum
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show -(((s + 1 : ℕ) : ℂ) * (w + 2 * π * I)) =
    -(((s + 1 : ℕ) : ℂ) * w) + -(((s + 1 : ℕ) : ℂ) * (2 * π * I)) by ring, Complex.exp_add,
    Complex.exp_neg (((s + 1 : ℕ) : ℂ) * (2 * π * I)), Complex.exp_natCast_mul,
    Complex.exp_two_pi_mul_I, one_pow, inv_one, mul_one]

theorem lamK_bound_shift {l : ℝ} (hl : 1 < l) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, -π ≤ w.im → w.im ≤ -(π / 2) - δ → R ≤ w.re →
      ‖lamK l (w + 2 * π * I) - endSum hl N (w + 2 * π * I)‖ ≤
        C * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
  obtain ⟨C₁, R₁, h₁⟩ := lamK_bound hl N
  have hπ := Real.pi_pos
  have hl0 : 0 < l := by linarith
  set c₀ := l - 1 - Real.log l with hc₀
  have hc₀pos : 0 < c₀ := by
    have := Real.log_lt_sub_one_of_pos hl0 (by linarith : l ≠ 1); linarith
  have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set c := c₀ * Real.sin δ with hc
  have hc0 : 0 < c := mul_pos hc₀pos hsd
  set M := Real.sqrt (2 * π) * (((N + 1).factorial : ℝ) / c ^ (N + 1)) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨|C₁| + M, max R₁ 0, fun w hw1 hw2 hwR => ?_⟩
  have hw0 : 0 ≤ w.re := (le_max_right _ _).trans hwR
  have hb1 := h₁ w (abs_le.2 ⟨hw1, by linarith⟩) ((le_max_left _ _).trans hwR)
  have hconn := lamK_add_two_pi_I l (w := w) (by linarith) (by linarith)
  rw [endSum_add_two_pi_I, hconn]
  -- the exponentially small term
  have hcos : Real.cos w.im ≤ -Real.sin δ := by
    rw [← Real.cos_neg w.im, ← Real.cos_add_pi_div_two δ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hare : (cexp w).re ≤ -(Real.exp w.re * Real.sin δ) := by
    rw [Complex.exp_re]
    have := mul_le_mul_of_nonneg_left hcos (Real.exp_pos w.re).le
    linarith
  have hT : ‖(Real.sqrt (2 * π) : ℂ) * cexp (cexp w * (l - 1 - Real.log l)) * cexp (-(w / 2)) *
      (scaledGamma (-cexp w))⁻¹‖ ≤ M * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp, Complex.norm_exp]
    have hsg : ‖(scaledGamma (-cexp w))⁻¹‖ ≤ 1 :=
      norm_inv_scaledGamma_le_one (by
        rw [neg_re]; nlinarith [Real.exp_pos w.re])
    have hre1 : (cexp w * ((l : ℂ) - 1 - Real.log l)).re = (cexp w).re * c₀ := by
      rw [show (l : ℂ) - 1 - (Real.log l : ℂ) = ((c₀ : ℝ) : ℂ) by rw [hc₀]; push_cast; ring,
        mul_comm, re_ofReal_mul, mul_comm]
    have hre2 : (-(w / 2)).re = -(w.re / 2) := by simp
    rw [hre1, hre2]
    have he1 : Real.exp ((cexp w).re * c₀) ≤ Real.exp (-(c * Real.exp w.re)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hare hc₀pos.le
      rw [hc]; linarith
    have he2 : Real.exp (-(w.re / 2)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    have he3 := exp_neg_mul_le_pow hc0 (N + 1) (Real.exp_pos w.re)
    have he4 : Real.exp w.re ^ (N + 1) = Real.exp (((N + 1 : ℕ) : ℝ) * w.re) := by
      rw [← Real.exp_natCast_mul]
    rw [he4] at he3
    calc Real.sqrt (2 * π) * Real.exp ((cexp w).re * c₀) * Real.exp (-(w.re / 2)) *
          ‖(scaledGamma (-cexp w))⁻¹‖
        ≤ Real.sqrt (2 * π) * Real.exp (-(c * Real.exp w.re)) * 1 * 1 := by
          gcongr
      _ ≤ Real.sqrt (2 * π) * (((N + 1).factorial : ℝ) / c ^ (N + 1) /
            Real.exp (((N + 1 : ℕ) : ℝ) * w.re)) * 1 * 1 := by gcongr
      _ = M * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
          rw [hM, Real.exp_neg]; ring
  have hre : (w + 2 * π * I).re = w.re := by simp
  calc ‖lamK l w - (Real.sqrt (2 * π) : ℂ) * cexp (cexp w * (l - 1 - Real.log l)) *
        cexp (-(w / 2)) * (scaledGamma (-cexp w))⁻¹ - endSum hl N w‖
      ≤ ‖lamK l w - endSum hl N w‖ + ‖(Real.sqrt (2 * π) : ℂ) *
          cexp (cexp w * (l - 1 - Real.log l)) * cexp (-(w / 2)) * (scaledGamma (-cexp w))⁻¹‖ := by
        rw [show lamK l w - (Real.sqrt (2 * π) : ℂ) * cexp (cexp w * (l - 1 - Real.log l)) *
            cexp (-(w / 2)) * (scaledGamma (-cexp w))⁻¹ - endSum hl N w =
          (lamK l w - endSum hl N w) - (Real.sqrt (2 * π) : ℂ) *
            cexp (cexp w * (l - 1 - Real.log l)) * cexp (-(w / 2)) * (scaledGamma (-cexp w))⁻¹ by
          ring]
        exact norm_sub_le _ _
    _ ≤ |C₁| * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) +
        M * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) :=
        add_le_add (hb1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) hT
    _ = _ := by ring

/-- **`Γ(a, λa)`, `λ > 1`, for `|ph a| ≤ 3π/2 − δ`.** -/
theorem lamK_bound_ext {l : ℝ} (hl : 1 < l) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (N : ℕ) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re →
      ‖lamK l w - endSum hl N w‖ ≤ C * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
  obtain ⟨C₁, R₁, h₁⟩ := lamK_bound hl N
  obtain ⟨C₂, R₂, h₂⟩ := lamK_bound_shift hl hδ hδ' N
  have hπ := Real.pi_pos
  have hpos : ∀ w : ℂ, -π ≤ w.im → w.im ≤ 3 * π / 2 - δ → max R₁ R₂ ≤ w.re →
      ‖lamK l w - endSum hl N w‖ ≤ max C₁ C₂ * Real.exp (-(((N + 1 : ℕ) : ℝ) * w.re)) := by
    intro w hw1 hw2 hwR
    have hE := Real.exp_pos (-(((N + 1 : ℕ) : ℝ) * w.re))
    rcases le_or_gt w.im π with h | h
    · exact (h₁ w (abs_le.2 ⟨hw1, h⟩) ((le_max_left _ _).trans hwR)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)
    · have h' := h₂ (w - 2 * π * I) (by simp; linarith) (by simp; linarith)
        (by simpa using (le_max_right _ _).trans hwR)
      rw [sub_add_cancel] at h'
      have hre : (w - 2 * π * I).re = w.re := by simp
      rw [hre] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le)
  refine ⟨max C₁ C₂, max R₁ R₂, fun w hw hwR => ?_⟩
  rcases le_total 0 w.im with h0 | h0
  · exact hpos w (by linarith) (abs_le.1 hw).2 hwR
  · have h := hpos (starRingEnd ℂ w) (by simp; linarith) (by simp; linarith [(abs_le.1 hw).1])
      (by simpa using hwR)
    rw [lamK_conj, endSum_conj, ← map_sub, Complex.norm_conj, Complex.conj_re] at h
    exact h

/-- **DLMF 8.11.7**: `Γ(a, z) ∼ z^a e^{−z} ∑ (−a)^k b_k(λ)/(z − a)^{2k+1}`, `z = λa`, `λ > 1`, as
`a → ∞` in `|ph a| ≤ 3π/2 − δ`: `a = e^w` and `z = e^{w + ln λ}` on the Riemann surface of the
logarithm (`ph a = ℑw`, `z^a = e^{a(w + ln λ)}`), uniformly in the sector. -/
theorem dlmf_8_11_7_sector {l : ℝ} (hl : 1 < l) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re →
      ‖incGammaUpperW (cexp w) (w + Real.log l) -
        cexp (cexp w * (w + Real.log l)) * cexp (-(l * cexp w)) *
          ∑ k ∈ Finset.range n, (-cexp w) ^ k * (((temmeB k).eval l : ℝ) : ℂ) /
            ((l : ℂ) * cexp w - cexp w) ^ (2 * k + 1)‖ ≤
        C * ‖cexp (cexp w * (w + Real.log l)) * cexp (-(l * cexp w))‖ / ‖cexp w‖ ^ (n + 1) := by
  obtain ⟨C, R, hC⟩ := lamK_bound_ext hl hδ hδ' n
  refine ⟨C, R, fun w hw hwR => ?_⟩
  have h := hC w hw hwR
  have ha0 : cexp w ≠ 0 := Complex.exp_ne_zero w
  have hsum : endSum hl n w = ∑ k ∈ Finset.range n, (-cexp w) ^ k *
      (((temmeB k).eval l : ℝ) : ℂ) / ((l : ℂ) * cexp w - cexp w) ^ (2 * k + 1) := by
    rw [temme_sum ha0 (by linarith : l ≠ 1), endSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [endCoeff_eq, Complex.exp_neg, ← Complex.exp_natCast_mul, div_eq_mul_inv]
  have h1 : cexp (cexp w * (w + Real.log l)) * cexp (-(cexp w * (w + Real.log l))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : cexp (-(l * cexp w)) * cexp (l * cexp w) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have key : incGammaUpperW (cexp w) (w + Real.log l) -
      cexp (cexp w * (w + Real.log l)) * cexp (-(l * cexp w)) * endSum hl n w =
      cexp (cexp w * (w + Real.log l)) * cexp (-(l * cexp w)) * (lamK l w - endSum hl n w) := by
    rw [lamK]
    linear_combination (-incGammaUpperW (cexp w) (w + Real.log l)) *
      (cexp (-(l * cexp w)) * cexp (l * cexp w) * h1 + h2)
  rw [← hsum, key, norm_mul]
  have hna : ‖cexp w‖ ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * w.re) := by
    rw [Complex.norm_exp, ← Real.exp_natCast_mul]
  rw [hna]
  calc ‖cexp (cexp w * (w + Real.log l)) * cexp (-(l * cexp w))‖ * ‖lamK l w - endSum hl n w‖ ≤
      ‖cexp (cexp w * (w + Real.log l)) * cexp (-(l * cexp w))‖ *
        (C * Real.exp (-(((n + 1 : ℕ) : ℝ) * w.re))) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by rw [Real.exp_neg]; ring

end Azurite.DLMF
