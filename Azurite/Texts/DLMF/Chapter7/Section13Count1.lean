/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Count2

@[expose] public section

/-!
# §7.13(i): the zeros of `erf` in the counting squares

The entire function `E(z) = erf(z)/z` (`E(0) = 2/√π`) satisfies
`E(e^{iπ/4} iū) = conj E(e^{iπ/4}u)`.
So the boundary phase of `u ↦ E(e^{iπ/4}u)` on the top and left edges of the square `[0, X]²` is
the reflected phase from the right and bottom edges.
- On the bottom edge `ℜE > 0` (`E(e^{iπ/4} r) = √2 (C − iS)/r`).
- On the right edge, `E = −(erfc v − 1)/v` (`right_edge_phase` with `c = 1`).

The total change is `4π(N − 1)`, and the zeros (all simple) are symmetric under `u ↦ iū`. Hence
`erf` has exactly `N − 1` zeros `v = e^{iπ/4}u` with `u ∈ (0, X)²` and `ℑu < ℜu` (`erf_card`).
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `E(z) = erf(z)/z`, extended by `E(0) = 2/√π`. -/
noncomputable def erfDiv : ℂ → ℂ := dslope erf 0

theorem erfDiv_of_ne {z : ℂ} (hz : z ≠ 0) : erfDiv z = erf z / z := by
  rw [erfDiv, dslope_of_ne _ hz, slope_def_field]
  simp [erf]

theorem erfDiv_zero : erfDiv 0 = 2 / ((√π : ℝ) : ℂ) := by
  rw [erfDiv, dslope_same, (hasDerivAt_erf 0).deriv]
  simp

theorem differentiable_erfDiv : Differentiable ℂ erfDiv := by
  have := (Complex.differentiableOn_dslope (f := erf) (s := univ) (c := 0)
    Filter.univ_mem).2 dlmf_7_2_i_erf_entire.differentiableOn
  exact fun z => (this z (mem_univ z)).differentiableAt (Filter.univ_mem)

theorem erfDiv_reflect (u : ℂ) : erfDiv (ω8 * (I * conj u)) = conj (erfDiv (ω8 * u)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [map_zero, mul_zero, erfDiv_zero, map_div₀, map_ofNat, Complex.conj_ofReal]
  have hv : ω8 * u ≠ 0 := mul_ne_zero ω8_ne_zero hu
  have e : ω8 * (I * conj u) = -conj (ω8 * u) := by
    rw [map_mul, ← mul_assoc, ω8_mul_I]; ring
  have hv' : -conj (ω8 * u) ≠ 0 := neg_ne_zero.2 ((map_ne_zero _).2 hv)
  rw [e, erfDiv_of_ne hv', erfDiv_of_ne hv, erf_neg, erf_conj, map_div₀]
  ring

theorem erfDiv_ω8_real {r : ℝ} (hr : 0 < r) :
    erfDiv (ω8 * r) =
      ((√2 / r : ℝ) : ℂ) * (fresnelCR (fresnelVar r) - I * fresnelSR (fresnelVar r)) := by
  have hv : ω8 * r ≠ 0 := mul_ne_zero ω8_ne_zero (ofReal_ne_zero.2 hr.ne')
  rw [erfDiv_of_ne hv, erf_ω8_mul]
  have h2 : ((√2 : ℝ) : ℂ) * ω8 = 1 + I := by
    rw [ω8_eq, ← mul_assoc, ← ofReal_mul,
      show √2 * (√2 / 2) = (√2 * √2) / 2 by ring, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← h2]
  have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hω := ω8_ne_zero
  push_cast
  field_simp

theorem re_erfDiv_ω8_pos {r : ℝ} (hr : 0 ≤ r) : 0 < (erfDiv (ω8 * r)).re := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h, ofReal_zero, mul_zero, erfDiv_zero, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
    exact div_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)
  · rw [erfDiv_ω8_real h, re_ofReal_mul]
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero]
    exact mul_pos (div_pos (by positivity) h) (fresnelR_pos (mul_pos h (by positivity))).1

theorem arg_diag {X : ℝ} (hX : 0 < X) : arg ((X : ℂ) + X * I) = π / 4 := by
  rw [show (X : ℂ) + X * I = ((2 * X : ℝ) : ℂ) * ((1 / 2 : ℂ) + (1 / 2 : ℂ) * I) by push_cast; ring,
    arg_ofReal_mul (by positivity) _, arg_half_add_half_I]

variable {X : ℝ} {N : ℕ}

/-- The phase of `E(e^{iπ/4} u)` on the right edge: `E(v) = −(erfc v − 1)/v`. -/
theorem hasPhase_erfDiv_right (hX : 0 < X) {y θ : ℝ}
    (h : HasPhase (erfc (ω8 * ((X : ℂ) + y * I)) - 1) θ) :
    HasPhase (erfDiv (ω8 * ((X : ℂ) + y * I)))
      (θ + π + -(π / 4 + arg ((X : ℂ) + y * I)) + 2 * π * ((-1 : ℤ) : ℝ)) := by
  have hv := right_ne_zero (X := X) (y := y) hX
  have e : erfDiv (ω8 * ((X : ℂ) + y * I)) =
      -(erfc (ω8 * ((X : ℂ) + y * I)) - 1) * (ω8 * ((X : ℂ) + y * I))⁻¹ := by
    rw [erfDiv_of_ne hv, dlmf_7_2_2, div_eq_mul_inv]; ring
  rw [e]
  exact (h.neg.mul (hasPhase_ω8.mul (hasPhase_arg _)).inv).add_int (-1)

/-- **The count for `erf`**: `u ↦ E(e^{iπ/4} u)` has `2(N − 1)` zeros (with multiplicity) in the
open square `(0, X)²`, `X² = 2πN − 5π/4`. -/
theorem erfDiv_count (hS : SquareSide X N) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X) ∧ erfDiv (ω8 * u) = 0) ∧
      ((∑ u ∈ Z, (analyticOrderAt (fun u => erfDiv (ω8 * u)) u).toNat : ℕ) : ℝ) = 2 * (N - 1) := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  set F : ℂ → ℂ := fun u => erfDiv (ω8 * u) with hF
  have hFd : Differentiable ℂ F := differentiable_erfDiv.comp (differentiable_id.const_mul _)
  obtain ⟨θR, cR, pR, hR0, hRX⟩ := right_edge_phase hS (c := 1) one_pos one_le_two
  set θb : ℝ → ℝ := fun r => arg (F r)
  set θr : ℝ → ℝ := fun y =>
    θR y + π + -(π / 4 + arg ((X : ℂ) + y * I)) + 2 * π * ((-1 : ℤ) : ℝ)
  have pb : ∀ r ∈ Icc 0 X, F r ≠ 0 ∧ HasPhase (F r) (θb r) := fun r hr => by
    have := re_erfDiv_ω8_pos hr.1
    refine ⟨fun h => by simp only [hF] at h; rw [h, zero_re] at this; exact lt_irrefl _ this,
      hasPhase_arg _⟩
  have pr : ∀ y ∈ Icc 0 X, F ((X : ℂ) + y * I) ≠ 0 ∧ HasPhase (F ((X : ℂ) + y * I)) (θr y) := by
    intro y hy
    obtain ⟨hne, hph⟩ := pR y hy
    refine ⟨?_, hasPhase_erfDiv_right hX hph⟩
    have hv := right_ne_zero (X := X) (y := y) hX
    simp only [hF]
    rw [erfDiv_of_ne hv]
    refine div_ne_zero ?_ hv
    intro h; apply hne; rw [dlmf_7_2_2, h]; push_cast; ring
  have cb : ContinuousOn θb (Icc 0 X) :=
    ContinuousOn.arg_comp ((hFd.continuous.comp continuous_ofReal).continuousOn) fun r hr =>
      mem_slitPlane_of_re_pos (re_erfDiv_ω8_pos hr.1)
  have cr : ContinuousOn θr (Icc 0 X) := by
    refine ((cR.add continuousOn_const).add (continuousOn_const.add ?_).neg).add continuousOn_const
    exact ContinuousOn.arg_comp (by fun_prop) fun y _ => right_mem_slitPlane hX
  set θ₀ : ℝ → ℝ := fun t => θb (t * X)
  set θ₁ : ℝ → ℝ := fun t => θr ((t - 1) * X)
  set θ₂ : ℝ → ℝ := fun t => -θr (X - (t - 2) * X) + 2 * π * ((2 * ((N : ℤ) - 1) : ℤ) : ℝ)
  set θ₃ : ℝ → ℝ := fun t => -θb (X - (t - 3) * X) + 2 * π * ((2 * ((N : ℤ) - 1) : ℤ) : ℝ)
  have mt0 : MapsTo (fun t : ℝ => t * X) (Icc 0 1) (Icc 0 X) := fun t ht =>
    ⟨mul_nonneg ht.1 hX.le, by nlinarith [ht.2]⟩
  have mt1 : MapsTo (fun t : ℝ => (t - 1) * X) (Icc 1 2) (Icc 0 X) := fun t ht =>
    ⟨mul_nonneg (by linarith [ht.1]) hX.le, by nlinarith [ht.2]⟩
  have mt2 : MapsTo (fun t : ℝ => X - (t - 2) * X) (Icc 2 3) (Icc 0 X) := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have mt3 : MapsTo (fun t : ℝ => X - (t - 3) * X) (Icc 3 4) (Icc 0 X) := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have c₀ : ContinuousOn θ₀ (Icc 0 1) := cb.comp (by fun_prop) mt0
  have c₁ : ContinuousOn θ₁ (Icc 1 2) := cr.comp (by fun_prop) mt1
  have c₂ : ContinuousOn θ₂ (Icc 2 3) := ((cr.comp (by fun_prop) mt2).neg).add continuousOn_const
  have c₃ : ContinuousOn θ₃ (Icc 3 4) := ((cb.comp (by fun_prop) mt3).neg).add continuousOn_const
  -- reflections
  have refl2 : ∀ t ∈ Icc (2 : ℝ) 3, F (toComplexPath hS.rect.path t) =
      conj (F ((X : ℂ) + ((X - (t - 2) * X : ℝ) : ℂ) * I)) := by
    intro t ht
    have e : (((X - (t - 2) * X) : ℝ) : ℂ) + X * I =
        I * conj ((X : ℂ) + ((X - (t - 2) * X : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hS.pt2 ht, e]
    exact erfDiv_reflect _
  have refl3 : ∀ t ∈ Icc (3 : ℝ) 4, F (toComplexPath hS.rect.path t) =
      conj (F ((X - (t - 3) * X : ℝ) : ℂ)) := by
    intro t ht
    have e : (((X - (t - 3) * X) : ℝ) : ℂ) * I = I * conj (((X - (t - 3) * X : ℝ) : ℂ)) := by
      rw [Complex.conj_ofReal]; ring
    rw [hS.pt3 ht, e]
    exact erfDiv_reflect _
  have p₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasPhase (F (toComplexPath hS.rect.path t)) (θ₀ t) := by
    intro t ht; rw [hS.pt0 ht]; exact (pb _ (mt0 ht)).2
  have p₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasPhase (F (toComplexPath hS.rect.path t)) (θ₁ t) := by
    intro t ht; rw [hS.pt1 ht]; exact (pr _ (mt1 ht)).2
  have p₂ : ∀ t ∈ Icc (2 : ℝ) 3, HasPhase (F (toComplexPath hS.rect.path t)) (θ₂ t) := by
    intro t ht; rw [refl2 t ht]; exact (pr _ (mt2 ht)).2.conj.add_int _
  have p₃ : ∀ t ∈ Icc (3 : ℝ) 4, HasPhase (F (toComplexPath hS.rect.path t)) (θ₃ t) := by
    intro t ht; rw [refl3 t ht]; exact (pb _ (mt3 ht)).2.conj.add_int _
  have hF0 : ∀ t ∈ Icc (0 : ℝ) 4, F (toComplexPath hS.rect.path t) ≠ 0 := by
    intro t ht
    by_cases h1 : t ≤ 1
    · rw [hS.pt0 ⟨ht.1, h1⟩]; exact (pb _ (mt0 ⟨ht.1, h1⟩)).1
    by_cases h2 : t ≤ 2
    · rw [hS.pt1 ⟨by linarith, h2⟩]; exact (pr _ (mt1 ⟨by linarith, h2⟩)).1
    by_cases h3 : t ≤ 3
    · rw [refl2 t ⟨by linarith, h3⟩]
      exact (map_ne_zero _).2 (pr _ (mt2 ⟨by linarith, h3⟩)).1
    · rw [refl3 t ⟨by linarith, ht.2⟩]
      exact (map_ne_zero _).2 (pb _ (mt3 ⟨by linarith, ht.2⟩)).1
  -- the bottom-right corner
  have hm1 : θb X = θr 0 := by
    have h1 := (pb X ⟨hX.le, le_rfl⟩).2
    have h2 := (pr 0 ⟨le_rfl, hX.le⟩).2
    rw [show (X : ℂ) + ((0 : ℝ) : ℂ) * I = X by simp] at h2
    refine h1.eq h2 (pb X ⟨hX.le, le_rfl⟩).1 ?_
    have a1 : |θb X| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_erfDiv_ω8_pos hX.le))
    have a2 : |arg (1 - erfc (ω8 * X) / ((1 : ℝ) : ℂ))| < π / 2 := by
      refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
      have := right_regionI hS one_pos le_rfl hS.ys_nonneg
      simpa using this
    have e : θr 0 = arg (1 - erfc (ω8 * X) / ((1 : ℝ) : ℂ)) - π / 4 := by
      simp only [θr, hR0]
      rw [show (X : ℂ) + ((0 : ℝ) : ℂ) * I = X by simp, arg_ofReal_of_nonneg hX.le]
      push_cast; ring
    rw [e]
    rw [abs_lt] at a1 a2 ⊢
    constructor <;> linarith
  have m₁ : θ₀ 1 = θ₁ 1 := by simp only [θ₀, θ₁, one_mul, sub_self, zero_mul]; exact hm1
  have m₂ : θ₁ 2 = θ₂ 2 := by
    simp only [θ₁, θ₂]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, show X - (2 - 2) * X = X by ring]
    have h1 := (pr X ⟨hX.le, le_rfl⟩).2
    have h2 := h1.conj.add_int (2 * ((N : ℤ) - 1))
    have hc : conj (F ((X : ℂ) + X * I)) = F ((X : ℂ) + X * I) := by
      have := erfDiv_reflect ((X : ℂ) + X * I)
      rw [show I * conj ((X : ℂ) + X * I) = (X : ℂ) + X * I by
        simp [map_add, Complex.conj_ofReal]; ring_nf; rw [I_sq]; ring] at this
      exact this.symm
    rw [hc] at h2
    refine h1.eq h2 (pr X ⟨hX.le, le_rfl⟩).1 ?_
    have e : θr X - 2 * π * ((N : ℝ) - 1) =
        (θR X - (2 * π * N - π / 4 - arg ((X : ℂ) + X * I))) + π / 2 -
          2 * arg ((X : ℂ) + X * I) := by
      simp only [θr]; push_cast; ring
    have hd := arg_diag hX
    rw [hd] at e
    push_cast
    rw [abs_le] at hRX
    rw [abs_lt]
    constructor <;> nlinarith
  have m₃ : θ₂ 3 = θ₃ 3 := by
    simp only [θ₂, θ₃]
    rw [show X - (3 - 2) * X = 0 by ring, show X - (3 - 3) * X = X by ring, hm1]
  obtain ⟨Z, hZ, -, hsum⟩ := rect_phase_principle_glue hS.rect hFd hF0 θ₀ θ₁ θ₂ θ₃ c₀ c₁ c₂ c₃
    p₀ p₁ p₂ p₃ m₁ m₂ m₃
  refine ⟨Z, fun u => (hZ u).trans (by simp [SquareSide.rect, hF]), ?_⟩
  rw [hsum]
  have e0 : θb 0 = 0 := by
    simp only [θb, hF, ofReal_zero, mul_zero, erfDiv_zero]
    rw [← ofReal_ofNat, ← ofReal_div, arg_ofReal_of_nonneg (by positivity)]
  have e4 : θ₃ 4 = -θb 0 + 2 * π * (2 * ((N : ℝ) - 1)) := by
    simp only [θ₃]; rw [show X - (4 - 3) * X = 0 by ring]; push_cast; ring
  have e00 : θ₀ 0 = θb 0 := by simp only [θ₀, zero_mul]
  rw [e4, e00, e0]
  field_simp
  ring

/-- The zeros of `u ↦ E(e^{iπ/4} u)` are simple. -/
theorem analyticOrderAt_erfDiv {u₀ : ℂ} (hu : erfDiv (ω8 * u₀) = 0) :
    analyticOrderAt (fun u => erfDiv (ω8 * u)) u₀ = 1 := by
  have hu0 : u₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero, erfDiv_zero] at hu
    exact div_ne_zero two_ne_zero sqrt_pi_ne_zero hu
  have hv0 : ω8 * u₀ ≠ 0 := mul_ne_zero ω8_ne_zero hu0
  have herf : erf (ω8 * u₀) = 0 := by
    rw [erfDiv_of_ne hv0] at hu
    exact (div_eq_zero_iff.1 hu).resolve_right hv0
  set g : ℂ → ℂ := fun u => erf (ω8 * u) / (ω8 * u)
  have hev : (fun u => erfDiv (ω8 * u)) =ᶠ[𝓝 u₀] g := by
    filter_upwards [isOpen_ne.mem_nhds hu0] with u hu
    exact erfDiv_of_ne (mul_ne_zero ω8_ne_zero hu)
  have hd : HasDerivAt g (2 / ((√π : ℝ) : ℂ) * cexp (-(ω8 * u₀) ^ 2) * ω8 / (ω8 * u₀)) u₀ := by
    have h1 := (hasDerivAt_erf (ω8 * u₀)).comp u₀ ((hasDerivAt_id u₀).const_mul ω8)
    have h2 := (hasDerivAt_id u₀).const_mul ω8
    have h := h1.div h2 hv0
    refine h.congr_deriv ?_
    simp only [Function.comp_def, mul_one, herf, zero_mul, sub_zero, id]
    field_simp
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((differentiable_erfDiv.comp (differentiable_id.const_mul _)).analyticAt u₀) hu ?_
  rw [hev.deriv_eq, hd.deriv]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero sqrt_pi_ne_zero)
    (Complex.exp_ne_zero _)) ω8_ne_zero) hv0

theorem erf_ω8_diag_ne_zero {u : ℂ} (hu : u ≠ 0) (hd : u.re = u.im) : erf (ω8 * u) ≠ 0 := by
  intro h
  rcases dlmf_7_13_i_axes h with h0 | ⟨hre, -⟩
  · exact mul_ne_zero ω8_ne_zero hu h0
  · exact hre (by rw [ω8_mul_re, hd, sub_self, mul_zero])

/-- **The count for `erf`, by cardinality**: exactly `N − 1` zeros `v = e^{iπ/4} u` of `erf` with
`u ∈ (0, X)²` and `ℑu < ℜu`. -/
theorem erf_card (hS : SquareSide X N) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X ∧ u.im < u.re) ∧
      erf (ω8 * u) = 0) ∧ (Z.card : ℝ) = N - 1 := by
  classical
  obtain ⟨W, hW, hsum⟩ := erfDiv_count hS
  have hord : ((∑ u ∈ W, (analyticOrderAt (fun u => erfDiv (ω8 * u)) u).toNat : ℕ) : ℝ) =
      W.card := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [analyticOrderAt_erfDiv ((hW u).1 hu).2]
    simp
  rw [hord] at hsum
  have hne0 : ∀ u ∈ W, u ≠ 0 := fun u hu h => by
    have := ((hW u).1 hu).1.1.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have herf : ∀ u ∈ W, erf (ω8 * u) = 0 := fun u hu => by
    have h := ((hW u).1 hu).2
    rw [erfDiv_of_ne (mul_ne_zero ω8_ne_zero (hne0 u hu))] at h
    exact (div_eq_zero_iff.1 h).resolve_right (mul_ne_zero ω8_ne_zero (hne0 u hu))
  have hdiag : ∀ u ∈ W, u.re ≠ u.im := fun u hu hd =>
    erf_ω8_diag_ne_zero (hne0 u hu) hd (herf u hu)
  set refl : ℂ → ℂ := fun u => I * conj u
  have hrefl_re : ∀ u, (refl u).re = u.im := fun u => by simp [refl]
  have hrefl_im : ∀ u, (refl u).im = u.re := fun u => by simp [refl]
  have hrefl_mem : ∀ u ∈ W, refl u ∈ W := fun u hu => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hW u).1 hu
    refine (hW _).2 ⟨⟨by rw [hrefl_re]; exact h2, by rw [hrefl_im]; exact h1⟩, ?_⟩
    simp only [refl]
    rw [erfDiv_reflect, h3, map_zero]
  have hinv : ∀ u, refl (refl u) = u := fun u => by
    simp only [refl, map_mul, Complex.conj_I, Complex.conj_conj]
    linear_combination (-u) * I_sq
  set Z := W.filter fun u => u.im < u.re
  refine ⟨Z, fun u => ?_, ?_⟩
  · simp only [Z, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hlt⟩
      exact ⟨⟨((hW u).1 hu).1.1, ((hW u).1 hu).1.2, hlt⟩, herf u hu⟩
    · rintro ⟨⟨h1, h2, hlt⟩, h3⟩
      refine ⟨(hW u).2 ⟨⟨h1, h2⟩, ?_⟩, hlt⟩
      have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1.1
      rw [erfDiv_of_ne (mul_ne_zero ω8_ne_zero hu0), h3, zero_div]
  · have hsplit := Finset.card_filter_add_card_filter_not (s := W) (fun u : ℂ => u.im < u.re)
    have hcard : (W.filter fun u => ¬ u.im < u.re).card = Z.card := by
      refine Finset.card_bij (fun u _ => refl u) (fun u hu => ?_) (fun a _ b _ h => ?_)
        (fun b hb => ?_)
      · simp only [Z, Finset.mem_filter, not_lt] at hu ⊢
        refine ⟨hrefl_mem u hu.1, ?_⟩
        rw [hrefl_re, hrefl_im]
        exact lt_of_le_of_ne hu.2 (hdiag u hu.1)
      · simpa [hinv] using congrArg refl h
      · simp only [Z, Finset.mem_filter] at hb
        refine ⟨refl b, ?_, hinv b⟩
        simp only [Finset.mem_filter, not_lt]
        refine ⟨hrefl_mem b hb.1, ?_⟩
        rw [hrefl_re, hrefl_im]
        exact hb.2.le
    rw [hcard] at hsplit
    have : (W.card : ℝ) = 2 * Z.card := by
      rw [← hsplit]; push_cast; ring
    linarith

end Azurite.DLMF
