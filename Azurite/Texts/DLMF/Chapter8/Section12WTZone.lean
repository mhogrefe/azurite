/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WTRoute

@[expose] public section

/-!
# DLMF 8.12.8: the zone `e^u > 2` and the bound on the whole strip

`hp_caseB`, `hp_caseC`: the two horizontal moves in the `p`-plane (to `ℜp ≥ 2|ℑp| + 2`, or to
the circle `|p| = 2`). `TGeom.zoneT`: the remainder bound at every point of the strip
`|ψ − θ| ≤ 2π − δ₁`, on the sheet `k = 0` (`ψ ≤ π`) or `k = 1` (`ψ > π`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- The move to `ℜp ≥ 2|ℑp| + 2`, when `|ℑp| ≥ 2` or `ℜp ≥ 0`. -/
theorem hp_caseB {p : ℂ} (hpsq : 4 < p.re ^ 2 + p.im ^ 2) (hB : 2 ≤ |p.im| ∨ 0 ≤ p.re) :
    0 ≤ max 0 (2 * |p.im| + 2 - p.re) ∧
      2 * |p.im| + 2 ≤ p.re + max 0 (2 * |p.im| + 2 - p.re) ∧
      (∀ t ∈ Icc 0 (max 0 (2 * |p.im| + 2 - p.re)), 2 ≤ ‖p + (t : ℂ)‖) ∧
      ∀ t ∈ Icc 0 (max 0 (2 * |p.im| + 2 - p.re)), 1 + (t : ℂ) / p ∈ slitPlane := by
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hpsq; simp at hpsq; linarith
  refine ⟨le_max_left _ _, by have := le_max_right 0 (2 * |p.im| + 2 - p.re); linarith,
    fun t ht => ?_, fun t ht => ?_⟩
  · refine two_le_norm_of_sq ?_
    rw [sq_norm_add_ofReal]
    rcases hB with hB | hB
    · have h4 : 4 ≤ p.im ^ 2 := by
        have h1 := sq_abs p.im
        have h2 : (2 : ℝ) ^ 2 ≤ |p.im| ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
        linarith
      linarith [sq_nonneg (p.re + t)]
    · have h1 : p.re ^ 2 ≤ (p.re + t) ^ 2 := pow_le_pow_left₀ hB (by linarith [ht.1]) 2
      linarith
  · by_cases him0 : p.im = 0
    · have hre0 : 0 ≤ p.re := by
        rcases hB with hB | hB
        · rw [him0] at hB; norm_num at hB
        · exact hB
      have hrepos : 0 < p.re := by
        rcases hre0.eq_or_lt with h0 | h0
        · rw [him0, ← h0] at hpsq; norm_num at hpsq
        · exact h0
      refine slit_of_re_pos hp0 ?_
      rw [him0]
      have : 0 < p.re * (p.re + t) := mul_pos hrepos (by linarith [ht.1])
      linarith
    · rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact slit_of_im_ne h0 him0

/-- The move to the circle `|p| = 2`, when `|ℑp| < 2` and `ℜp < 0`. -/
theorem hp_caseC {p : ℂ} (hpsq : 4 < p.re ^ 2 + p.im ^ 2) (hB1 : |p.im| < 2) (hB2 : p.re < 0) :
    ∃ T : ℝ, 0 ≤ T ∧ (p.re + T) ^ 2 + p.im ^ 2 = 4 ∧
      (∀ t ∈ Icc 0 T, 2 ≤ ‖p + (t : ℂ)‖) ∧ ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / p ∈ slitPlane := by
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hpsq; simp at hpsq; linarith
  have him2 : p.im ^ 2 < 4 := by
    have h1 := sq_abs p.im
    have h2 : |p.im| ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hB1 (abs_nonneg _) (by norm_num)
    linarith
  set r := Real.sqrt (4 - p.im ^ 2) with hr
  have hr2 : r ^ 2 = 4 - p.im ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrle : r ≤ -p.re := by
    have h1 : r ^ 2 ≤ (-p.re) ^ 2 := by rw [neg_sq]; linarith
    exact le_of_sq_le_sq h1 (by linarith)
  refine ⟨-p.re - r, by linarith, by rw [show p.re + (-p.re - r) = -r by ring, neg_sq, hr2]; ring,
    fun t ht => ?_, fun t ht => ?_⟩
  · refine two_le_norm_of_sq ?_
    rw [sq_norm_add_ofReal]
    have h1 : r ≤ -(p.re + t) := by linarith [ht.2]
    have h2 : r ^ 2 ≤ (-(p.re + t)) ^ 2 := pow_le_pow_left₀ hr0.le h1 2
    rw [neg_sq] at h2
    linarith
  · have h1 : p.re + t < 0 := by linarith [ht.2]
    refine slit_of_re_pos hp0 ?_
    have : 0 < p.re * (p.re + t) := mul_pos_of_neg_of_neg hB2 h1
    linarith [sq_nonneg p.im]

theorem sq_norm_pOf (u ψ : ℝ) : (pOf u ψ).re ^ 2 + (pOf u ψ).im ^ 2 = Real.exp u ^ 2 := by
  have h1 : ‖pOf u ψ‖ ^ 2 = (pOf u ψ).re ^ 2 + (pOf u ψ).im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  rw [← h1, norm_pOf]

namespace TGeom

variable {c : ℂ} {R B : ℂ → ℂ} {δ₁ b D₀ : ℝ} (G : TGeom c R B δ₁ b D₀)
include G

/-- The zone `e^u > 2` on the sheet `k ∈ {0, 1}`: `ψ = ψ₀ + 2πk`, `|ψ₀| ≤ π`. -/
theorem zoneHigh {u ψ₀ : ℝ} (k : ℤ) (hk : k = 0 ∨ k = 1) (hψ₀ : |ψ₀| ≤ π)
    (hstr : ∀ r ∈ uIcc (ψ₀ + 2 * π * k) (2 * π * k), |r - arg c| ≤ 2 * π - δ₁)
    (hx : 2 < Real.exp u) :
    BdG c R (D₀ + remC c * b * JT) u (ψ₀ + 2 * π * k) := by
  have hcb := G.hcb
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpi := Real.pi_pos
  have hJ1 : 0 ≤ 2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2 + Real.sqrt 3 / (1 / 4) := by
    positivity
  set p := pOf u ψ₀ with hp
  have hpsq : 4 < p.re ^ 2 + p.im ^ 2 := by rw [hp, sq_norm_pOf]; nlinarith
  -- the anchor on the sheet `k`
  have hanch : ∀ u' ψ' : ℝ, ψ' ∈ uIcc ψ₀ 0 → 2 ≤ Real.exp u' → 3 / 4 ≤ Real.cos ψ' →
      BdG c R D₀ u' (ψ' + 2 * π * k) := by
    intro u' ψ' hm hx' hcos
    have habs : |ψ'| ≤ π := by
      rw [abs_le] at hψ₀ ⊢
      rcases mem_uIcc.mp hm with h | h <;> constructor <;> linarith [h.1, h.2]
    have hstr' := hstr (ψ' + 2 * π * k) (by
      rcases mem_uIcc.mp hm with h | h
      · rw [mem_uIcc]; left; constructor <;> linarith [h.1, h.2]
      · rw [mem_uIcc]; right; constructor <;> linarith [h.1, h.2])
    rcases hk with rfl | rfl
    · simp only [Int.cast_zero, mul_zero, add_zero] at hstr' ⊢
      exact G.hanch0 u' ψ' habs hstr' hx' hcos
    · simp only [Int.cast_one, mul_one] at hstr' ⊢
      exact G.hanch1 u' ψ' habs hstr' hx' hcos
  by_cases hB : 2 ≤ |p.im| ∨ 0 ≤ p.re
  · obtain ⟨hT0, hTr, hp2, hslit⟩ := hp_caseB hpsq hB
    obtain ⟨u', ψ', hm, hp', htr⟩ := ghp_step G.h k hψ₀ hstr hT0 hp2 hslit
    have hre' : Real.exp u' * Real.cos ψ' = p.re + max 0 (2 * |p.im| + 2 - p.re) := by
      have := congrArg Complex.re hp'
      rw [pOf_re] at this
      simpa using this
    have him' : Real.exp u' * Real.sin ψ' = p.im := by
      have := congrArg Complex.im hp'
      rw [pOf_im] at this
      simpa using this
    have hE' := Real.exp_pos u'
    have hx' : 2 ≤ Real.exp u' := by
      have h1 := Real.cos_le_one ψ'
      have h2 : Real.exp u' * Real.cos ψ' ≤ Real.exp u' * 1 :=
        mul_le_mul_of_nonneg_left h1 hE'.le
      linarith [abs_nonneg p.im]
    have hcos' : 3 / 4 ≤ Real.cos ψ' :=
      cos_ge_of_re hE' (Real.sin_sq_add_cos_sq ψ') hre' him' (by linarith)
    refine (htr _ G.hD₀ (hanch u' ψ' hm hx' hcos')).mono ?_
    unfold JT
    nlinarith
  · push Not at hB
    obtain ⟨T, hT0, hcirc, hp2, hslit⟩ := hp_caseC hpsq hB.1 hB.2
    obtain ⟨u', ψ', hm, hp', htr⟩ := ghp_step G.h k hψ₀ hstr hT0 hp2 hslit
    have hx' : Real.exp u' ≤ 2 := by
      have h2 := sq_norm_pOf u' ψ'
      rw [hp', sq_norm_add_ofReal, hcirc] at h2
      by_contra hgt
      push Not at hgt
      have : (2 : ℝ) ^ 2 < Real.exp u' ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hstr' := hstr (ψ' + 2 * π * k) (by
      rcases mem_uIcc.mp hm with h | h
      · rw [mem_uIcc]; left; constructor <;> linarith [h.1, h.2]
      · rw [mem_uIcc]; right; constructor <;> linarith [h.1, h.2])
    have hD : 0 ≤ D₀ + remC c * b * (2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2 +
        Real.sqrt 3 / (1 / 4)) := by
      have := G.hD₀; have := mul_nonneg hcb hJ1; linarith
    refine (htr _ hD (G.zoneLow hstr' hx')).mono (le_of_eq ?_)
    unfold JT; ring

/-- **The remainder bound on the whole strip** `|ψ − θ| ≤ 2π − δ₁`. -/
theorem zoneT {u ψ : ℝ} (hψ : |ψ - arg c| ≤ 2 * π - δ₁) :
    BdG c R (D₀ + remC c * b * JT) u ψ := by
  have hcb := G.hcb
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpi := Real.pi_pos
  have hθ1 := G.hθ1; have hθ2 := arg_le_pi c; have hδ := G.hδ; have hδ0 := G.h.hδ₁
  by_cases hx : Real.exp u ≤ 2
  · refine (G.zoneLow hψ hx).mono ?_
    unfold JT
    nlinarith
  push Not at hx
  have hlow : -π < ψ := by linarith [(abs_le.mp hψ).1]
  have hup : ψ ≤ 3 * π - δ₁ := by linarith [(abs_le.mp hψ).2]
  rcases le_or_gt ψ π with hk | hk
  · have := G.zoneHigh (u := u) (ψ₀ := ψ) 0 (Or.inl rfl) (by rw [abs_le]; constructor <;> linarith)
      (fun r hr => by
        simp only [Int.cast_zero, mul_zero, add_zero] at hr
        exact TGeom.strip_between hψ G.strip_zero hr) hx
    simpa using this
  · have := G.zoneHigh (u := u) (ψ₀ := ψ - 2 * π) 1 (Or.inr rfl)
      (by rw [abs_le]; constructor <;> linarith)
      (fun r hr => by
        simp only [Int.cast_one, mul_one, sub_add_cancel] at hr
        exact TGeom.strip_between hψ (G.strip_mid (by positivity) (by linarith)) hr) hx
    simpa using this

end TGeom

end Azurite.DLMF
