/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Edge

@[expose] public section

/-!
# §7.13(ii): the solutions of `erfc v = 2` in the counting squares

In the square `[0, X]²` of `u = e^{−iπ/4} v`, with `X² = 2πN − 5π/4`, the function
`erfc(e^{iπ/4} u) − 2` has `N − 1` zeros, counted with multiplicity (`erfc_two_count`).

Its phase along the boundary:
- **Bottom** (`v` on `ph v = π/4`): `π + ph(1 + erf v)`, where `ℜ(1 + erf v) = 1 + C + S ≥ 1`.
- **Right**: `right_edge_phase` with `c = 2`.
- **Top**: `erfc v − 2 = −erfc(−v)`, through 7.12.1 at `−v`.
- **Left** (`ph v = 3π/4`): `−(1 − i) e^{iy²}(g + if)`.

The phases agree at the corners, and the total change is `2π(N − 1)`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem continuous_fresnelCR : Continuous fresnelCR :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_fresnelCR x).continuousAt

theorem continuous_fresnelSR : Continuous fresnelSR :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_fresnelSR x).continuousAt

theorem continuous_fresnelAuxFR : Continuous fresnelAuxFR := by
  unfold fresnelAuxFR
  have := continuous_fresnelCR; have := continuous_fresnelSR
  fun_prop

theorem continuous_fresnelAuxGR : Continuous fresnelAuxGR := by
  unfold fresnelAuxGR
  have := continuous_fresnelCR; have := continuous_fresnelSR
  fun_prop

theorem fresnelAuxR_zero : fresnelAuxFR 0 = 1 / 2 ∧ fresnelAuxGR 0 = 1 / 2 := by
  simp [fresnelAuxFR, fresnelAuxGR, dlmf_7_3_F3_zero]

theorem arg_half_add_half_I : arg ((1 / 2 : ℂ) + (1 / 2 : ℂ) * I) = π / 4 := by
  have h := arg_mul_cos_add_sin_mul_I (r := √2 / 2) (by positivity) (θ := π / 4)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  rw [← h]
  congr 1
  have : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← ofReal_mul]
    rw [show √2 / 2 * (√2 / 2) = (√2 * √2) / 4 by ring, Real.mul_self_sqrt (by norm_num)]
    push_cast; norm_num
  push_cast at this ⊢
  linear_combination (-(1 + I)) * this

theorem hasPhase_one_sub_I : HasPhase (1 - I) (-(π / 4)) := by
  have h := hasPhase_ω8.conj.mul_ofReal_pos (r := √2) (by positivity)
  convert h using 1
  rw [conj_ω8]
  have : ((√2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, show √2 * (√2 / 2) = (√2 * √2) / 2 by ring,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination (-(1 - I)) * this

theorem fresnelVar_sq (r : ℝ) : π / 2 * fresnelVar r ^ 2 = r ^ 2 := by
  rw [fresnelVar, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
  field_simp

/-! ### The left edge -/

/-- On the left edge `u = iy`: `erfc v − 2 = −(1 − i) e^{iy²}(g(τ) + if(τ))`. -/
theorem hasPhase_left_two (y : ℝ) :
    HasPhase (erfc (ω8 * ((y : ℂ) * I)) - 2)
      ((-(π / 4) + (y ^ 2 + arg (fresnelAuxGR (fresnelVar y) + I * fresnelAuxFR (fresnelVar y))))
        + π) := by
  have e : erfc (ω8 * ((y : ℂ) * I)) - 2 = -erfc (conj ω8 * y) := by
    rw [show ω8 * ((y : ℂ) * I) = -(conj ω8 * y) by linear_combination (y : ℂ) * ω8_mul_I,
      dlmf_7_4_2]
    ring
  rw [e, erfc_conj_ω8_mul]
  refine (hasPhase_one_sub_I.mul ((hasPhase_exp _).congr ?_ |>.mul (hasPhase_arg _))).neg
  rw [show π / 2 * I * ((fresnelVar y : ℝ) : ℂ) ^ 2 = ((π / 2 * fresnelVar y ^ 2 : ℝ) : ℂ) * I by
    push_cast; ring, fresnelVar_sq]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]

theorem left_two_ne_zero {y : ℝ} (hy : 0 ≤ y) : erfc (ω8 * ((y : ℂ) * I)) - 2 ≠ 0 := by
  have e : erfc (ω8 * ((y : ℂ) * I)) - 2 = -erfc (conj ω8 * y) := by
    rw [show ω8 * ((y : ℂ) * I) = -(conj ω8 * y) by linear_combination (y : ℂ) * ω8_mul_I,
      dlmf_7_4_2]
    ring
  rw [e, erfc_conj_ω8_mul]
  refine neg_ne_zero.2 (mul_ne_zero (sub_ne_zero.2 ?_) (mul_ne_zero (Complex.exp_ne_zero _) ?_))
  · intro h; have := congrArg Complex.im h; simp at this
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(fresnelAuxR_pos (x := fresnelVar y) (mul_nonneg hy (by positivity))).2]

/-! ### The bottom edge -/

theorem re_one_add_erf_ω8 {r : ℝ} (hr : 0 ≤ r) : 1 ≤ (1 + erf (ω8 * r)).re := by
  rw [erf_ω8_mul]
  have hτ : 0 ≤ fresnelVar r := mul_nonneg hr (by positivity)
  have hC : 0 ≤ fresnelCR (fresnelVar r) := by
    rcases eq_or_lt_of_le hτ with h | h
    · rw [← h, dlmf_7_3_F3_zero.1]
    · exact (fresnelR_pos h).1.le
  have hS : 0 ≤ fresnelSR (fresnelVar r) := by
    rcases eq_or_lt_of_le hτ with h | h
    · rw [← h, dlmf_7_3_F3_zero.2]
    · exact (fresnelR_pos h).2.le
  simp
  linarith

theorem bottom_two {r : ℝ} (hr : 0 ≤ r) :
    erfc (ω8 * r) - 2 ≠ 0 ∧ HasPhase (erfc (ω8 * r) - 2) (arg (1 + erf (ω8 * r)) + π) := by
  have e : erfc (ω8 * r) - 2 = -(1 + erf (ω8 * r)) := by rw [dlmf_7_2_2]; ring
  have hre := re_one_add_erf_ω8 hr
  rw [e]
  refine ⟨neg_ne_zero.2 fun h => ?_, (hasPhase_arg _).neg⟩
  rw [h, zero_re] at hre; norm_num at hre

/-! ### The top edge -/

theorem top_neg_ne_zero {X x : ℝ} (hX : 0 < X) : -(ω8 * ((x : ℂ) + X * I)) ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero ω8_ne_zero fun h => by
    have := congrArg Complex.im h; simp at this; linarith)

theorem SquareSide.eta_top {X : ℝ} {N : ℕ} (hS : SquareSide X N) {x : ℝ} (hx : x ∈ Icc 0 X) :
    ‖erfcEta (-(ω8 * ((x : ℂ) + X * I)))‖ ≤ 1 / 8 := by
  refine hS.eta _ (top_neg_ne_zero hS.pos) (abs_arg_le_pi_div_two_iff.2 ?_) ?_
  · rw [neg_re, ω8_mul_re]
    have : ((x : ℂ) + X * I).re - ((x : ℂ) + X * I).im = x - X := by simp
    rw [this]
    nlinarith [hx.2, (by positivity : (0 : ℝ) ≤ √2 / 2)]
  · rw [norm_neg, norm_mul, norm_ω8, one_mul]
    have := abs_im_le_norm ((x : ℂ) + X * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at this
    rwa [abs_of_pos hS.pos] at this

theorem im_neg_sq_top (X x : ℝ) :
    (-(-(ω8 * ((x : ℂ) + X * I))) ^ 2).im = X ^ 2 - x ^ 2 := by
  rw [neg_sq, mul_pow, ω8_sq]; simp [sq]

theorem top_two {X x : ℝ} (hX : 0 < X) :
    erfc (ω8 * ((x : ℂ) + X * I)) - 2 =
      -(cexp (-(-(ω8 * ((x : ℂ) + X * I))) ^ 2) *
        (((√π : ℝ) : ℂ) * (ω8 * -((x : ℂ) + X * I)))⁻¹ *
          (1 + erfcEta (-(ω8 * ((x : ℂ) + X * I))))) := by
  have hv := top_neg_ne_zero (x := x) hX
  have e : erfc (ω8 * ((x : ℂ) + X * I)) - 2 = -erfc (-(ω8 * ((x : ℂ) + X * I))) := by
    rw [dlmf_7_4_2]; ring
  rw [e, erfc_eq_eta hv, div_eq_mul_inv, show ω8 * -((x : ℂ) + X * I) = -(ω8 * ((x : ℂ) + X * I))
    by ring]

theorem hasPhase_top_two {X x : ℝ} (hX : 0 < X) :
    HasPhase (erfc (ω8 * ((x : ℂ) + X * I)) - 2)
      (((X ^ 2 - x ^ 2) + -(π / 4 + (arg ((x : ℂ) + X * I) + π)) +
        arg (1 + erfcEta (-(ω8 * ((x : ℂ) + X * I))))) + π) := by
  rw [top_two hX]
  exact ((((hasPhase_exp _).congr (im_neg_sq_top X x)).mul
    ((hasPhase_ω8.mul (hasPhase_arg _).neg).mul_ofReal_pos
      (Real.sqrt_pos.2 Real.pi_pos)).inv).mul (hasPhase_arg _)).neg

theorem top_two_ne_zero {X : ℝ} {N : ℕ} (hS : SquareSide X N) {x : ℝ} (hx : x ∈ Icc 0 X) :
    erfc (ω8 * ((x : ℂ) + X * I)) - 2 ≠ 0 := by
  have hX := hS.pos
  have h1 := (re_pos_abs_arg_one_add_le (hS.eta_top hx) (by norm_num)).1
  rw [top_two hX]
  refine neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (inv_ne_zero (mul_ne_zero sqrt_pi_ne_zero (mul_ne_zero ω8_ne_zero ?_)))) ?_)
  · exact neg_ne_zero.2 fun h => by have := congrArg Complex.im h; simp at this; linarith
  · intro h; rw [h, zero_re] at h1; exact lt_irrefl _ h1

/-! ### The counting square -/

/-- The side `X_N = √(2πN − 5π/4)` of the `N`-th counting square. -/
noncomputable def sqX (N : ℕ) : ℝ := √(2 * π * N - 5 * π / 4)

/-- For all large `N` the square side `X_N` satisfies the hypotheses `SquareSide`. -/
theorem squareSide_eventually : ∃ N₀ : ℕ, ∀ N ≥ N₀, SquareSide (sqX N) N := by
  obtain ⟨C, hC⟩ := norm_erfcEta_le
  set K : ℝ := max 4096 (8 * |C| + 1)
  refine ⟨⌈(K + 5) / 6⌉₊, fun N hN => ?_⟩
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hN' : (K + 5) / 6 ≤ N := (Nat.ceil_le.1 hN)
  have hK : K ≤ 2 * π * N - 5 * π / 4 := by
    have : 6 * (N : ℝ) - 5 ≤ 2 * π * N - 5 * π / 4 := by nlinarith [N.cast_nonneg (α := ℝ)]
    rw [div_le_iff₀ (by norm_num)] at hN'
    linarith
  have hK1 : 4096 ≤ K := le_max_left _ _
  have hK2 : 8 * |C| + 1 ≤ K := le_max_right _ _
  have hsq : sqX N ^ 2 = 2 * π * N - 5 * π / 4 := Real.sq_sqrt (by linarith)
  have hX0 : 0 ≤ sqX N := Real.sqrt_nonneg _
  refine ⟨?_, fun v hv harg hvX => ?_, hsq⟩
  · nlinarith
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine (hC v hv harg).trans ?_
    have h2 : sqX N ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hX0 hvX 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self C]

variable {X : ℝ} {N : ℕ}

/-- The square `[0, X]²`. -/
noncomputable def SquareSide.rect (hS : SquareSide X N) : Rect := ⟨0, X, 0, X, hS.pos, hS.pos⟩

theorem SquareSide.pt0 (hS : SquareSide X N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toComplexPath hS.rect.path t = ((t * X : ℝ) : ℂ) := by
  rw [hS.rect.toComplexPath_eq_seg (k := 0) (by norm_num) (by simpa using ht), Rect.seg0]
  apply Complex.ext <;> simp [SquareSide.rect]

theorem SquareSide.pt1 (hS : SquareSide X N) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    toComplexPath hS.rect.path t = (X : ℂ) + (((t - 1) * X : ℝ) : ℂ) * I := by
  rw [hS.rect.toComplexPath_eq_seg (k := 1) (by norm_num) (by norm_num; exact ht), Rect.seg1]
  apply Complex.ext <;> simp [SquareSide.rect]

theorem SquareSide.pt2 (hS : SquareSide X N) {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    toComplexPath hS.rect.path t = (((X - (t - 2) * X) : ℝ) : ℂ) + X * I := by
  rw [hS.rect.toComplexPath_eq_seg (k := 2) (by norm_num) (by norm_num; exact ht), Rect.seg2]
  apply Complex.ext <;> simp [SquareSide.rect]; ring

theorem SquareSide.pt3 (hS : SquareSide X N) {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 4) :
    toComplexPath hS.rect.path t = (((X - (t - 3) * X) : ℝ) : ℂ) * I := by
  rw [hS.rect.toComplexPath_eq_seg (k := 3) (by norm_num) (by norm_num; exact ht), Rect.seg3]
  apply Complex.ext <;> simp [SquareSide.rect]; ring

/-- **The count**: `erfc(e^{iπ/4} u) − 2` has `N − 1` zeros (with multiplicity) in the open square
`(0, X)²`, `X² = 2πN − 5π/4`. -/
theorem erfc_two_count (hS : SquareSide X N) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X) ∧ erfc (ω8 * u) - 2 = 0) ∧
      (∀ u ∈ Z, analyticOrderAt (fun u => erfc (ω8 * u) - 2) u ≠ ⊤) ∧
      ((∑ u ∈ Z, (analyticOrderAt (fun u => erfc (ω8 * u) - 2) u).toNat : ℕ) : ℝ) = N - 1 := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  set F : ℂ → ℂ := fun u => erfc (ω8 * u) - 2 with hF
  have hFd : Differentiable ℂ F :=
    (dlmf_7_2_i_erfc_entire.comp (differentiable_id.const_mul _)).sub_const _
  obtain ⟨θR, cR, pR, hR0, hRX⟩ := right_edge_phase hS (c := 2) two_pos le_rfl
  set g : ℝ → ℂ := fun y => fresnelAuxGR (fresnelVar y) + I * fresnelAuxFR (fresnelVar y)
  have hg : ∀ y, 0 ≤ y → 0 < (g y).re := fun y hy => by
    simp only [g, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_zero, add_zero]
    exact (fresnelAuxR_pos (mul_nonneg hy (by positivity))).2
  set θ₀ : ℝ → ℝ := fun t => arg (1 + erf (ω8 * ((t * X : ℝ) : ℂ))) + π
  set θ₁ : ℝ → ℝ := fun t => θR ((t - 1) * X)
  set θ₂ : ℝ → ℝ := fun t =>
    (((X ^ 2 - (X - (t - 2) * X) ^ 2) +
      -(π / 4 + (arg ((((X - (t - 2) * X) : ℝ) : ℂ) + X * I) + π)) +
      arg (1 + erfcEta (-(ω8 * ((((X - (t - 2) * X) : ℝ) : ℂ) + X * I))))) + π) +
    2 * π * ((N : ℤ) : ℝ)
  set θ₃ : ℝ → ℝ := fun t =>
    ((-(π / 4) + ((X - (t - 3) * X) ^ 2 + arg (g (X - (t - 3) * X)))) + π) +
    2 * π * (((N : ℤ) - 1 : ℤ) : ℝ)
  have mt0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * X := fun t ht => mul_nonneg ht.1 hX.le
  have mt1 : MapsTo (fun t : ℝ => (t - 1) * X) (Icc 1 2) (Icc 0 X) := fun t ht =>
    ⟨mul_nonneg (by linarith [ht.1]) hX.le, by nlinarith [ht.2]⟩
  have mt2 : ∀ t ∈ Icc (2 : ℝ) 3, X - (t - 2) * X ∈ Icc 0 X := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have mt3 : ∀ t ∈ Icc (3 : ℝ) 4, 0 ≤ X - (t - 3) * X := fun t ht => by nlinarith [ht.2]
  -- continuity
  have c₀ : ContinuousOn θ₀ (Icc 0 1) := by
    refine ContinuousOn.add (ContinuousOn.arg_comp (by
      exact (continuous_const.add (dlmf_7_2_i_erf_entire.continuous.comp (by fun_prop)))
        |>.continuousOn) fun t ht => mem_slitPlane_of_re_pos ?_) continuousOn_const
    exact lt_of_lt_of_le one_pos (re_one_add_erf_ω8 (mt0 t ht))
  have c₁ : ContinuousOn θ₁ (Icc 1 2) := cR.comp (by fun_prop) mt1
  have c₂ : ContinuousOn θ₂ (Icc 2 3) := by
    have a1 : ContinuousOn (fun t : ℝ => arg ((((X - (t - 2) * X) : ℝ) : ℂ) + X * I))
        (Icc 2 3) :=
      ContinuousOn.arg_comp (by fun_prop) fun t _ => mem_slitPlane_iff.2 (Or.inr (by
        simp; exact hX.ne'))
    have a2 : ContinuousOn
        (fun t : ℝ => arg (1 + erfcEta (-(ω8 * ((((X - (t - 2) * X) : ℝ) : ℂ) + X * I)))))
        (Icc 2 3) := by
      refine ContinuousOn.arg_comp ?_ fun t ht => mem_slitPlane_of_re_pos
        (re_pos_abs_arg_one_add_le (hS.eta_top (mt2 t ht)) (by norm_num)).1
      exact continuousOn_const.add (continuousOn_erfcEta.comp (by fun_prop)
        fun t _ => top_neg_ne_zero hX)
    refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add
      (by fun_prop) (continuousOn_const.add (a1.add continuousOn_const)).neg) a2)
      continuousOn_const) continuousOn_const
  have c₃ : ContinuousOn θ₃ (Icc 3 4) := by
    have a1 : ContinuousOn (fun t : ℝ => arg (g (X - (t - 3) * X))) (Icc 3 4) := by
      refine ContinuousOn.arg_comp ?_ fun t ht => mem_slitPlane_of_re_pos (hg _ (mt3 t ht))
      have := continuous_fresnelAuxGR; have := continuous_fresnelAuxFR
      simp only [g, fresnelVar]
      fun_prop
    refine ContinuousOn.add (ContinuousOn.add (continuousOn_const.add
      ((by fun_prop : ContinuousOn (fun t : ℝ => (X - (t - 3) * X) ^ 2) (Icc 3 4)).add a1))
      continuousOn_const) continuousOn_const
  -- phases
  have p₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasPhase (F (toComplexPath hS.rect.path t)) (θ₀ t) := by
    intro t ht; rw [hS.pt0 ht]; exact (bottom_two (mt0 t ht)).2
  have p₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasPhase (F (toComplexPath hS.rect.path t)) (θ₁ t) := by
    intro t ht; rw [hS.pt1 ht]; exact (pR _ (mt1 ht)).2
  have p₂ : ∀ t ∈ Icc (2 : ℝ) 3, HasPhase (F (toComplexPath hS.rect.path t)) (θ₂ t) := by
    intro t ht; rw [hS.pt2 ht]; exact (hasPhase_top_two hX).add_int N
  have p₃ : ∀ t ∈ Icc (3 : ℝ) 4, HasPhase (F (toComplexPath hS.rect.path t)) (θ₃ t) := by
    intro t ht; rw [hS.pt3 ht]; exact (hasPhase_left_two _).add_int ((N : ℤ) - 1)
  -- nonvanishing
  have hF0 : ∀ t ∈ Icc (0 : ℝ) 4, F (toComplexPath hS.rect.path t) ≠ 0 := by
    intro t ht
    by_cases h1 : t ≤ 1
    · rw [hS.pt0 ⟨ht.1, h1⟩]; exact (bottom_two (mt0 t ⟨ht.1, h1⟩)).1
    by_cases h2 : t ≤ 2
    · rw [hS.pt1 ⟨by linarith, h2⟩]; exact (pR _ (mt1 ⟨by linarith, h2⟩)).1
    by_cases h3 : t ≤ 3
    · rw [hS.pt2 ⟨by linarith, h3⟩]; exact top_two_ne_zero hS (mt2 t ⟨by linarith, h3⟩)
    · rw [hS.pt3 ⟨by linarith, ht.2⟩]; exact left_two_ne_zero (mt3 t ⟨by linarith, ht.2⟩)
  -- corners
  have m₁ : θ₀ 1 = θ₁ 1 := by
    simp only [θ₀, θ₁, sub_self, zero_mul, one_mul]
    rw [hR0]
    congr 1
    rw [show (((2 : ℝ)) : ℂ) = 2 by norm_num,
      show (1 : ℂ) - erfc (ω8 * X) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + erf (ω8 * X)) by
        rw [dlmf_7_2_2]; push_cast; ring, arg_ofReal_mul (by norm_num) _]
  have m₂ : θ₁ 2 = θ₂ 2 := by
    have h1 := p₁ 2 ⟨by norm_num, le_rfl⟩
    have h2 := p₂ 2 ⟨le_rfl, by norm_num⟩
    rw [hS.pt1 ⟨by norm_num, le_rfl⟩] at h1
    rw [hS.pt2 ⟨le_rfl, by norm_num⟩] at h2
    have e : (X : ℂ) + (((2 - 1) * X : ℝ) : ℂ) * I = (((X - (2 - 2) * X) : ℝ) : ℂ) + X * I := by
      push_cast; ring
    have hne : F ((((X - (2 - 2) * X) : ℝ) : ℂ) + X * I) ≠ 0 := by
      have := hF0 2 ⟨by norm_num, by norm_num⟩
      rwa [hS.pt2 ⟨le_rfl, by norm_num⟩] at this
    rw [e] at h1
    refine h1.eq h2 hne ?_
    have a2 :=
      (re_pos_abs_arg_one_add_le (hS.eta_top (mt2 2 ⟨le_rfl, by norm_num⟩)) (by norm_num)).2
    simp only [θ₁, θ₂] at hRX ⊢
    norm_num at hRX a2 ⊢
    have e2 : ((X : ℂ) + X * I) = (((X - (2 - 2) * X) : ℝ) : ℂ) + X * I := by push_cast; ring
    rw [abs_le] at a2 hRX
    rw [abs_lt]
    constructor <;> nlinarith
  have m₃ : θ₂ 3 = θ₃ 3 := by
    have h1 := p₂ 3 ⟨by norm_num, le_rfl⟩
    have h2 := p₃ 3 ⟨le_rfl, by norm_num⟩
    rw [hS.pt2 ⟨by norm_num, le_rfl⟩] at h1
    rw [hS.pt3 ⟨le_rfl, by norm_num⟩] at h2
    have e : (((X - (3 - 2) * X) : ℝ) : ℂ) + X * I = (((X - (3 - 3) * X) : ℝ) : ℂ) * I := by
      push_cast; ring
    have hne : F ((((X - (3 - 3) * X) : ℝ) : ℂ) * I) ≠ 0 := by
      have := hF0 3 ⟨by norm_num, by norm_num⟩
      rwa [hS.pt3 ⟨le_rfl, by norm_num⟩] at this
    rw [e] at h1
    refine h1.eq h2 hne ?_
    have a2 :=
      (re_pos_abs_arg_one_add_le (hS.eta_top (mt2 3 ⟨by norm_num, le_rfl⟩)) (by norm_num)).2
    have a3 : |arg (g (X - (3 - 3) * X))| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (hg _ (mt3 3 ⟨le_rfl, by norm_num⟩)))
    have a4 : arg ((((X - (3 - 2) * X) : ℝ) : ℂ) + X * I) = π / 2 := by
      rw [show (((X - (3 - 2) * X) : ℝ) : ℂ) + X * I = (X : ℂ) * I by push_cast; ring,
        arg_ofReal_mul hX _, arg_I]
    have key : θ₂ 3 - θ₃ 3 = π / 2 +
        arg (1 + erfcEta (-(ω8 * ((((X - (3 - 2) * X) : ℝ) : ℂ) + X * I)))) -
        arg (g (X - (3 - 3) * X)) := by
      simp only [θ₂, θ₃]
      rw [a4]
      push_cast
      ring
    rw [key]
    rw [abs_le] at a2
    rw [abs_lt] at a3 ⊢
    constructor <;> linarith
  obtain ⟨Z, hZ, hZt, hsum⟩ := rect_phase_principle_glue hS.rect hFd hF0 θ₀ θ₁ θ₂ θ₃ c₀ c₁ c₂ c₃
    p₀ p₁ p₂ p₃ m₁ m₂ m₃
  refine ⟨Z, fun u => (hZ u).trans (by simp [SquareSide.rect, hF]), hZt, ?_⟩
  rw [hsum]
  have e4 : θ₃ 4 = π + 2 * π * ((N : ℝ) - 1) := by
    simp only [θ₃, g]
    have hz : X - (4 - 3) * X = 0 := by ring
    rw [hz, fresnelVar, zero_mul, fresnelAuxR_zero.1, fresnelAuxR_zero.2]
    rw [show ((1 / 2 : ℝ) : ℂ) + I * ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) + (1 / 2 : ℂ) * I by
      push_cast; ring, arg_half_add_half_I]
    push_cast
    ring
  have e0 : θ₀ 0 = π := by simp [θ₀, erf]
  rw [e4, e0]
  field_simp
  ring

/-- The zeros of `erfc(e^{iπ/4} u) − 2` are simple. -/
theorem analyticOrderAt_erfc_two {u : ℂ} (hu : erfc (ω8 * u) - 2 = 0) :
    analyticOrderAt (fun u => erfc (ω8 * u) - 2) u = 1 := by
  have hd : HasDerivAt (fun u => erfc (ω8 * u) - 2)
      (-(2 / ((√π : ℝ) : ℂ)) * cexp (-(ω8 * u) ^ 2) * ω8) u := by
    have h :=
      ((hasDerivAt_erfc_complex (ω8 * u)).comp u ((hasDerivAt_id u).const_mul ω8)).sub_const 2
    refine h.congr_deriv ?_
    simp only [mul_one]
    ring
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ?_ hu ?_
  · exact ((dlmf_7_2_i_erfc_entire.comp (differentiable_id.const_mul _)).sub_const _).analyticAt u
  · rw [hd.deriv]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero two_ne_zero sqrt_pi_ne_zero))
      (Complex.exp_ne_zero _)) ω8_ne_zero

/-- **The count, by cardinality**: `erfc(e^{iπ/4} u) = 2` has exactly `N − 1` solutions in the open
square `(0, X)²`. -/
theorem erfc_two_card (hS : SquareSide X N) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X) ∧ erfc (ω8 * u) = 2) ∧
      (Z.card : ℝ) = N - 1 := by
  obtain ⟨Z, hZ, -, hsum⟩ := erfc_two_count hS
  refine ⟨Z, fun u => (hZ u).trans (by rw [sub_eq_zero]), ?_⟩
  rw [← hsum, Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [analyticOrderAt_erfc_two ((hZ u).1 hu).2]
  simp

end Azurite.DLMF
