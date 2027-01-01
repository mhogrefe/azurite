/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Poly

@[expose] public section

/-!
# DLMF §12.10: the comparison lemma

`Y″ − 2uY′ + κY = 0` (derivatives with respect to `ξ`) along a path on which `ℜξ` does not decrease, starting at `∞`: an approximate solution with the same limits
at `∞` differs from `Y` by at most `2/u` times the variation of the residual (`lg_compare`). The path is parametrized by a real variable, `dξ = r dx`.

With `E` the difference and `F = E_ξ`, both `F − 2uE` and `e^{−2uξ}F` have derivatives of the size of the residual, and `2uE = F − (F − 2uE)`.
-/

open Complex Set Filter Topology

namespace Azurite.DLMF

/-- `|g(X) − g(s)| ≤ B(X) − B(s)` if `|g′| ≤ B′`. -/
theorem lg_norm_sub_le_of_deriv_le {g g' : ℝ → ℂ} {B b : ℝ → ℝ} {s X : ℝ} (hsX : s ≤ X) (hg : ∀ x ∈ Icc s X, HasDerivAt g (g' x) x) (hB : ∀ x ∈ Icc s X, HasDerivAt B (b x) x)
    (h : ∀ x ∈ Icc s X, ‖g' x‖ ≤ b x) : ‖g X - g s‖ ≤ B X - B s := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := s) (b := X) (f := fun x => g x - g s) (f' := g') (B := fun x => B x - B s) (B' := b)
    (fun x hx => ((hg x hx).sub_const (g s)).continuousAt.continuousWithinAt) (fun x hx => ((hg x ⟨hx.1, hx.2.le⟩).sub_const (g s)).hasDerivWithinAt) (by simp)
    (fun x hx => ((hB x hx).sub_const (B s)).continuousAt.continuousWithinAt) (fun x hx => ((hB x ⟨hx.1, hx.2.le⟩).sub_const (B s)).hasDerivWithinAt) (fun x hx => h x ⟨hx.1, hx.2.le⟩)
  exact key (right_mem_Icc.2 hsX)

/-- `|g(s)| ≤ B(s)` if `|g′| ≤ −B′`, `B ≥ 0` and `g → 0` at `∞`. -/
theorem lg_norm_le_of_deriv_le {g g' : ℝ → ℂ} {B b : ℝ → ℝ} {s : ℝ} (hg : ∀ x, s ≤ x → HasDerivAt g (g' x) x) (hB : ∀ x, s ≤ x → HasDerivAt B (-b x) x)
    (h : ∀ x, s ≤ x → ‖g' x‖ ≤ b x) (hB0 : ∀ x, s ≤ x → 0 ≤ B x) (hlim : Tendsto g atTop (𝓝 0)) : ‖g s‖ ≤ B s := by
  have h1 : ∀ᶠ X in atTop, ‖g X - g s‖ ≤ B s := by
    filter_upwards [eventually_ge_atTop s] with X hX
    have := lg_norm_sub_le_of_deriv_le (B := fun x => -B x) (b := b) hX (fun x hx => hg x hx.1) (fun x hx => ((hB x hx.1).neg).congr_deriv (neg_neg _)) (fun x hx => h x hx.1)
    linarith [hB0 X hX]
  have h2 := le_of_tendsto (hlim.sub_const (g s)).norm h1
  rwa [zero_sub, norm_neg] at h2

/-- The comparison lemma. -/
theorem lg_compare {u x₁ : ℝ} (hu : 0 < u) {r ξ κ E F Res : ℝ → ℂ} {K k M m : ℝ → ℝ} (hξ : ∀ x, x₁ ≤ x → HasDerivAt ξ (r x) x) (hr : ∀ x, x₁ ≤ x → 0 ≤ (r x).re)
    (hE : ∀ x, x₁ ≤ x → HasDerivAt E (r x * F x) x) (hF : ∀ x, x₁ ≤ x → HasDerivAt F (r x * (2 * u * F x - κ x * E x - Res x)) x)
    (hK : ∀ x, x₁ ≤ x → HasDerivAt K (-k x) x) (hM : ∀ x, x₁ ≤ x → HasDerivAt M (-m x) x) (hk : ∀ x, x₁ ≤ x → ‖r x * κ x‖ ≤ k x) (hm : ∀ x, x₁ ≤ x → ‖r x * Res x‖ ≤ m x)
    (hK0 : ∀ x, x₁ ≤ x → 0 ≤ K x) (hM0 : ∀ x, x₁ ≤ x → 0 ≤ M x) (hKu : K x₁ ≤ u / 2) (hElim : Tendsto E atTop (𝓝 0)) (hFlim : Tendsto F atTop (𝓝 0)) {x : ℝ} (hx : x₁ ≤ x) :
    ‖E x‖ ≤ 2 / u * M x ∧ ‖F x‖ ≤ 2 * M x := by
  have hKanti : ∀ y, x₁ ≤ y → K y ≤ K x₁ := fun y hy => by
    have := lg_norm_sub_le_of_deriv_le (g := fun _ => (0 : ℂ)) (g' := fun _ => 0) (B := fun x => -K x) (b := k) hy (fun x _ => hasDerivAt_const x 0)
      (fun z hz => ((hK z hz.1).neg).congr_deriv (neg_neg _)) (fun z hz => by rw [norm_zero]; exact (norm_nonneg _).trans (hk z hz.1))
    simp only [sub_self, norm_zero] at this; linarith
  have hManti : ∀ y, x ≤ y → M y ≤ M x := fun y hy => by
    have := lg_norm_sub_le_of_deriv_le (g := fun _ => (0 : ℂ)) (g' := fun _ => 0) (B := fun x => -M x) (b := m) hy (fun x _ => hasDerivAt_const x 0)
      (fun z hz => ((hM z (hx.trans hz.1)).neg).congr_deriv (neg_neg _)) (fun z hz => by rw [norm_zero]; exact (norm_nonneg _).trans (hm z (hx.trans hz.1)))
    simp only [sub_self, norm_zero] at this; linarith
  -- `sup |E|`
  have hbdd : ∃ C, ∀ s, x ≤ s → ‖E s‖ ≤ C := by
    have h1 := hElim.norm.eventually_le_const (show ‖(0 : ℂ)‖ < 1 by simp)
    obtain ⟨X, hX⟩ := eventually_atTop.1 h1
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x X) (f := E) (fun s hs => (hE s (hx.trans hs.1)).continuousAt.continuousWithinAt)
    refine ⟨max C 1, fun s hs => ?_⟩
    rcases le_total s X with h | h
    · exact (hC s ⟨hs, h⟩).trans (le_max_left _ _)
    · exact (hX s h).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbdd
  set N := ⨆ s : Ici x, ‖E s‖ with hN
  have hba : BddAbove (range fun s : Ici x => ‖E s‖) := ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s s.2⟩
  have hEN : ∀ s, x ≤ s → ‖E s‖ ≤ N := fun s hs => le_ciSup hba ⟨s, hs⟩
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hEN x le_rfl)
  have hb (s : ℝ) (hs : x ≤ s) : ‖r s * (κ s * E s + Res s)‖ ≤ k s * N + m s := by
    rw [mul_add, ← mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hm s (hx.trans hs)))
    rw [norm_mul]
    exact mul_le_mul (hk s (hx.trans hs)) (hEN s hs) (norm_nonneg _) ((norm_nonneg _).trans (hk s (hx.trans hs)))
  have hBd (s : ℝ) (hs : x ≤ s) : HasDerivAt (fun y => K y * N + M y) (-(k s * N + m s)) s := (((hK s (hx.trans hs)).mul_const N).add (hM s (hx.trans hs))).congr_deriv (by ring)
  have hB0 (s : ℝ) (hs : x ≤ s) : 0 ≤ K s * N + M s := add_nonneg (mul_nonneg (hK0 s (hx.trans hs)) hN0) (hM0 s (hx.trans hs))
  -- `F − 2uE`
  have hG (s : ℝ) (hs : x ≤ s) : ‖F s - 2 * u * E s‖ ≤ K s * N + M s := by
    refine lg_norm_le_of_deriv_le (g := fun y => F y - 2 * u * E y) (g' := fun y => -(r y * (κ y * E y + Res y))) (b := fun y => k y * N + m y)
      (fun y hy => ((hF y (hx.trans (hs.trans hy))).sub ((hE y (hx.trans (hs.trans hy))).const_mul (2 * u : ℂ))).congr_deriv (by ring)) (fun y hy => hBd y (hs.trans hy))
      (fun y hy => by rw [norm_neg]; exact hb y (hs.trans hy)) (fun y hy => hB0 y (hs.trans hy)) ?_
    simpa using hFlim.sub (hElim.const_mul (2 * u : ℂ))
  -- `F e^{−2uξ}`
  have hFb (s : ℝ) (hs : x ≤ s) : ‖F s‖ ≤ K s * N + M s := by
    have hmono : ∀ y, s ≤ y → (ξ s).re ≤ (ξ y).re := fun y hy => by
      have hd : ∀ z ∈ Icc s y, HasDerivAt (fun z => (ξ z).re) (r z).re z := fun z hz => by
        exact (reCLM.hasFDerivAt.comp_hasDerivAt z (hξ z (hx.trans (hs.trans hz.1))))
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc s y) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(hd z (interior_subset hz)).deriv]; exact hr z (hx.trans (hs.trans (interior_subset hz).1)))
      exact hm (left_mem_Icc.2 hy) (right_mem_Icc.2 hy) hy
    have he (y : ℝ) (hy : s ≤ y) : ‖cexp (-(2 * u * (ξ y - ξ s)))‖ ≤ 1 := by
      rw [norm_exp, show (2 * (u : ℂ) * (ξ y - ξ s)) = ((2 * u : ℝ) : ℂ) * (ξ y - ξ s) by push_cast; ring, neg_re, re_ofReal_mul, sub_re]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (sub_nonneg.2 (hmono y hy))))
    have h := lg_norm_le_of_deriv_le (g := fun y => F y * cexp (-(2 * u * (ξ y - ξ s)))) (g' := fun y => -(cexp (-(2 * u * (ξ y - ξ s))) * (r y * (κ y * E y + Res y))))
      (B := fun y => K y * N + M y) (b := fun y => k y * N + m y) (s := s) (fun y hy => ?_) (fun y hy => hBd y (hs.trans hy)) (fun y hy => ?_) (fun y hy => hB0 y (hs.trans hy)) ?_
    · simpa using h
    · have h1 : HasDerivAt (fun y => -(2 * u * (ξ y - ξ s))) (-(2 * u * r y)) y := (((hξ y (hx.trans (hs.trans hy))).sub_const (ξ s)).const_mul (2 * u : ℂ)).neg
      exact ((hF y (hx.trans (hs.trans hy))).mul h1.cexp).congr_deriv (by ring)
    · rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (he y hy)).trans (hb y (hs.trans hy))
    · refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hFlim)
      filter_upwards [eventually_ge_atTop s] with y hy
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (he y hy)
  have hEb (s : ℝ) (hs : x ≤ s) : u * ‖E s‖ ≤ K s * N + M s := by
    have h1 : 2 * u * E s = F s - (F s - 2 * u * E s) := by ring
    have h2 : 2 * u * ‖E s‖ = ‖2 * u * E s‖ := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]; norm_num
    have h3 := norm_sub_le (F s) (F s - 2 * u * E s)
    rw [← h1, ← h2] at h3
    linarith [hG s hs, hFb s hs]
  have hsup : N ≤ N / 2 + M x / u := by
    have : Nonempty (Ici x) := ⟨⟨x, le_rfl⟩⟩
    refine ciSup_le fun s => ?_
    have h1 := hEb s s.2
    have h2 := mul_le_mul_of_nonneg_right ((hKanti s (hx.trans s.2)).trans hKu) hN0
    have h3 := hManti s s.2
    have h4 : u * ‖E s‖ ≤ u * (N / 2 + M x / u) := by
      have : u * (N / 2 + M x / u) = u / 2 * N + M x := by field_simp
      linarith
    exact le_of_mul_le_mul_left h4 hu
  have hN2 : N ≤ 2 / u * M x := by
    have : 2 / u * M x = 2 * (M x / u) := by ring
    linarith
  refine ⟨(hEN x le_rfl).trans hN2, (hFb x le_rfl).trans ?_⟩
  have h2 := mul_le_mul ((hKanti x hx).trans hKu) hN2 hN0 (by positivity)
  have : u / 2 * (2 / u * M x) = M x := by field_simp
  linarith

end Azurite.DLMF
