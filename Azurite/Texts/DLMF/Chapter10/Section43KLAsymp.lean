/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43KLKernel
public import Azurite.Texts.DLMF.Chapter10.Section43KLExp

@[expose] public section

/-!
# DLMF §10.43(v): the Kontorovich–Lebedev transform — the kernel for `Y → ∞`

`klS Y x ξ − sin(Yv)/(πv)`, `v = ln(ξ/x)`, is bounded for `ξ` in a compact interval, and `O(1/ln Y)` for fixed
`ξ ≠ x` (`exists_klS_asymp`). The leading terms of `klK_expansion` give the Dirichlet kernel exactly
(`integral_klMain`). All other terms are antisymmetric in `(x, ξ)` (`klw`), which gives the factor `ξ − x`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Bounds and Lipschitz constants -/

/-- `‖φ‖ ≤ m` and `φ` is `L`-Lipschitz on `[α, β]`. -/
def KlBd (α β m L : ℝ) (φ : ℝ → ℂ) : Prop :=
  (∀ z ∈ Icc α β, ‖φ z‖ ≤ m) ∧ ∀ z ∈ Icc α β, ∀ w ∈ Icc α β, ‖φ z - φ w‖ ≤ L * |z - w|

theorem KlBd.mono {α β m L m' L' : ℝ} {φ : ℝ → ℂ} (h : KlBd α β m L φ) (hm : m ≤ m') (hL : L ≤ L') :
    KlBd α β m' L' φ :=
  ⟨fun z hz => (h.1 z hz).trans hm, fun z hz w hw => (h.2 z hz w hw).trans (by gcongr)⟩

theorem KlBd.mul {α β m₁ L₁ m₂ L₂ : ℝ} {φ ψ : ℝ → ℂ} (h₁ : KlBd α β m₁ L₁ φ) (h₂ : KlBd α β m₂ L₂ ψ)
    (hm₁ : 0 ≤ m₁) (hL₁ : 0 ≤ L₁) :
    KlBd α β (m₁ * m₂) (m₁ * L₂ + L₁ * m₂) (fun z => φ z * ψ z) := by
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [norm_mul]; exact mul_le_mul (h₁.1 z hz) (h₂.1 z hz) (norm_nonneg _) hm₁
  · rw [show φ z * ψ z - φ w * ψ w = φ z * (ψ z - ψ w) + (φ z - φ w) * ψ w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul (h₁.1 z hz) (h₂.2 z hz w hw) (norm_nonneg _) hm₁
    have a2 := mul_le_mul (h₁.2 z hz w hw) (h₂.1 w hw) (norm_nonneg _) (by positivity)
    linarith

/-- `φ(x)ψ(z) − φ(z)ψ(x)`. -/
def klw (φ ψ : ℝ → ℂ) (x z : ℝ) : ℂ := φ x * ψ z - φ z * ψ x

theorem norm_klw_le {α β m₁ L₁ m₂ L₂ x z : ℝ} {φ ψ : ℝ → ℂ} (h₁ : KlBd α β m₁ L₁ φ)
    (h₂ : KlBd α β m₂ L₂ ψ) (hm₁ : 0 ≤ m₁) (hL₁ : 0 ≤ L₁) (hx : x ∈ Icc α β) (hz : z ∈ Icc α β) :
    ‖klw φ ψ x z‖ ≤ 2 * (m₁ * m₂) ∧ ‖klw φ ψ x z‖ ≤ (m₁ * L₂ + L₁ * m₂) * |x - z| := by
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul (h₁.1 x hx) (h₂.1 z hz) (norm_nonneg _) hm₁
    have a2 := mul_le_mul (h₁.1 z hz) (h₂.1 x hx) (norm_nonneg _) hm₁
    linarith
  · rw [klw, show φ x * ψ z - φ z * ψ x = φ x * (ψ z - ψ x) + (φ x - φ z) * ψ x by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul (h₁.1 x hx) (h₂.2 z hz x hx) (norm_nonneg _) hm₁
    have a2 := mul_le_mul (h₁.2 x hx z hz) (h₂.1 x hx) (norm_nonneg _) (by positivity)
    rw [abs_sub_comm z x] at a1
    linarith

/-- The factors of `klK_expansion` on `[α, β]`, for `|ℜq| ≤ 1`, `|ℑq| ≥ 1`. -/
theorem exists_klBd {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) : ∃ M : ℝ, 1 ≤ M ∧ KlBd α β M M (fun z => (z : ℂ)) ∧
    ∀ q : ℂ, |q.re| ≤ 1 → 1 ≤ |q.im| →
      KlBd α β M (M * |q.im|) (fun z => (z : ℂ) ^ q) ∧
      KlBd α β M (M / |q.im|) (fun z => klN q (z ^ 2)) ∧
      KlBd α β (M / |q.im|) (M / |q.im|) (fun z => klN q (z ^ 2) - 1) := by
  have hβ : 0 < β := hα.trans_le hαβ
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := α) (b := β)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    ).exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => p.1 ^ p.2) (fun p hp =>
      (Real.continuousAt_rpow p (Or.inl (hα.trans_le hp.1.1).ne')).continuousWithinAt)
  have hpow : ∀ z ∈ Icc α β, ∀ r : ℝ, |r| ≤ 2 → z ^ r ≤ max M₀ 0 := fun z hz r hr =>
    (le_abs_self _).trans ((hM₀ (z, r) ⟨hz, abs_le.1 hr⟩).trans (le_max_left _ _))
  set E := Real.exp (β ^ 2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set M := 1 + β + 2 * max M₀ 0 + (β ^ 2 + 2 * β) * E with hM
  have hm0 : 0 ≤ max M₀ 0 := le_max_right _ _
  have hp1 : 0 ≤ β ^ 2 * E := by positivity
  have hp2 : 0 ≤ 2 * β * E := by positivity
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  refine ⟨M, hM1, ⟨fun z hz => ?_, fun z hz w hw => ?_⟩, fun q hr hi => ?_⟩
  · rw [norm_real, Real.norm_of_nonneg (hα.le.trans hz.1)]; rw [hM]; nlinarith [hz.2]
  · rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg (z - w)]
  have hi0 : 0 < |q.im| := by linarith
  have hz2 : ∀ z ∈ Icc α β, |z ^ 2| ≤ β ^ 2 := fun z hz => by
    rw [abs_of_nonneg (sq_nonneg z)]
    exact pow_le_pow_left₀ (hα.le.trans hz.1) hz.2 2
  have hlip : ∀ z ∈ Icc α β, ∀ w ∈ Icc α β, ‖klN q (z ^ 2) - klN q (w ^ 2)‖ ≤ M / |q.im| * |z - w| :=
    fun z hz w hw => by
      refine (norm_klN_sub_le hi (hz2 z hz) (hz2 w hw)).trans ?_
      have h1 : |z ^ 2 - w ^ 2| ≤ 2 * β * |z - w| := by
        rw [show z ^ 2 - w ^ 2 = (z + w) * (z - w) by ring, abs_mul]
        gcongr
        rw [abs_of_pos (by linarith [hz.1, hw.1])]; linarith [hz.2, hw.2]
      have h2 : 2 * β * E ≤ M := by rw [hM]; nlinarith
      calc _ ≤ 2 * β * |z - w| * E / |q.im| := by gcongr
        _ = 2 * β * E / |q.im| * |z - w| := by ring
        _ ≤ _ := by gcongr
  have hone : ∀ z ∈ Icc α β, ‖klN q (z ^ 2) - 1‖ ≤ β ^ 2 * E / |q.im| := fun z hz => by
    have h := norm_klN_sub_le hi (hz2 z hz) (show |(0 : ℝ)| ≤ β ^ 2 by rw [abs_zero]; positivity)
    rw [klN_zero, sub_zero] at h
    refine h.trans ?_
    gcongr
    exact hz2 z hz
  refine ⟨⟨fun z hz => ?_, fun z hz w hw => ?_⟩, ⟨fun z hz => ?_, hlip⟩, ⟨fun z hz => ?_, fun z hz w hw => ?_⟩⟩
  · rw [norm_cpow_ofReal_pos (hα.trans_le hz.1)]
    refine (hpow z hz q.re (by linarith)).trans ?_
    rw [hM]; nlinarith
  · have hq : ‖q‖ ≤ 2 * |q.im| := by
      have := norm_le_abs_re_add_abs_im q; linarith
    have hder : ∀ t ∈ Icc α β, HasDerivWithinAt (fun z : ℝ => (z : ℂ) ^ q) (q * (t : ℂ) ^ (q - 1)) (Icc α β) t :=
      fun t ht => (hasDerivAt_cpow_ofReal q (hα.trans_le ht.1)).hasDerivWithinAt
    have hdb : ∀ t ∈ Icc α β, ‖q * (t : ℂ) ^ (q - 1)‖ ≤ 2 * |q.im| * max M₀ 0 := fun t ht => by
      rw [norm_mul, norm_cpow_ofReal_pos (hα.trans_le ht.1)]
      refine mul_le_mul hq (hpow t ht _ ?_) (Real.rpow_nonneg (hα.le.trans ht.1) _) (by positivity)
      rw [sub_re, one_re]; rw [abs_le] at hr ⊢; constructor <;> linarith [hr.1, hr.2]
    have h := (convex_Icc α β).norm_image_sub_le_of_norm_hasDerivWithin_le hder hdb hw hz
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have h2 : 2 * max M₀ 0 ≤ M := by rw [hM]; nlinarith
    calc _ = 2 * max M₀ 0 * |q.im| * |z - w| := by ring
      _ ≤ _ := by gcongr
  · have h1 := hone z hz
    have h2 : β ^ 2 * E / |q.im| ≤ β ^ 2 * E := div_le_self hp1 hi
    calc ‖klN q (z ^ 2)‖ = ‖(klN q (z ^ 2) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ β ^ 2 * E + 1 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      _ ≤ M := by rw [hM]; nlinarith
  · refine (hone z hz).trans ?_
    gcongr
    rw [hM]; nlinarith
  · rw [sub_sub_sub_cancel_right]; exact hlip z hz w hw

/-! ### The remainder -/

/-- The leading part of `4klG`. -/
noncomputable def klMain (X Z : ℝ) (p : ℂ) : ℂ :=
  (X : ℂ) ^ (-p) * (Z : ℂ) ^ (p - 1) - (Z : ℂ) ^ (-p) * (X : ℂ) ^ (p - 1)

theorem exists_klG_remainder {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℂ, 0 ≤ p.re →
    p.re ≤ 1 → 1 ≤ |p.im| → ∀ X ∈ Icc α β, ∀ Z ∈ Icc α β,
      ‖4 * klG (2 * X) (2 * Z) p - klMain X Z p‖ ≤ C * (1 / |p.im| + (‖klc p‖ + ‖klc (1 - p)‖)) ∧
      ‖4 * klG (2 * X) (2 * Z) p - klMain X Z p‖ ≤ C * (1 + (‖klc p‖ + ‖klc (1 - p)‖)) * |X - Z| := by
  obtain ⟨M, hM1, hid, hM⟩ := exists_klBd hα hαβ
  have hM0 : 0 < M := by linarith
  refine ⟨20 * M ^ 5, by positivity, fun p h0 h1 hi X hX Z hZ => ?_⟩
  set Y := |p.im| with hY
  have hY0 : 0 < Y := by linarith
  have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 (hα.trans_le hX.1).ne'
  have hZc : (Z : ℂ) ≠ 0 := ofReal_ne_zero.2 (hα.trans_le hZ.1).ne'
  have i1 : |(-p).im| = Y := by rw [neg_im, abs_neg]
  have i2 : |(p - 1).im| = Y := by simp [hY]
  have i3 : |(1 - p).im| = Y := by simp [hY]
  obtain ⟨a1, b1, c1⟩ := hM p (by rw [abs_le]; constructor <;> linarith) hi
  obtain ⟨a2, b2, c2⟩ := hM (-p) (by rw [neg_re, abs_le]; constructor <;> linarith) (by rw [i1]; exact hi)
  obtain ⟨a3, b3, c3⟩ := hM (p - 1) (by rw [sub_re, one_re, abs_le]; constructor <;> linarith)
    (by rw [i2]; exact hi)
  obtain ⟨a4, b4, c4⟩ := hM (1 - p) (by rw [sub_re, one_re, abs_le]; constructor <;> linarith)
    (by rw [i3]; exact hi)
  rw [i1] at a2 b2 c2
  rw [i2] at a3 b3 c3
  rw [i3] at a4 b4 c4
  have hYinv : 1 / Y ≤ 1 := by rw [div_le_one hY0]; exact hi
  have hMY : M / Y ≤ M := div_le_self hM0.le hi
  have hMY' : M ≤ M * Y := by nlinarith
  -- products
  have full : ∀ q : ℂ, KlBd α β M (M * Y) (fun z => (z : ℂ) ^ q) → KlBd α β M (M / Y) (fun z => klN q (z ^ 2)) →
      KlBd α β (M ^ 2) (2 * M ^ 2 * Y) (fun z => (z : ℂ) ^ q * klN q (z ^ 2)) := fun q ha hb =>
    (ha.mul hb hM0.le (by positivity)).mono (by rw [sq]) (by
      calc _ ≤ M * (M * Y) + M * Y * M := by gcongr; exact hMY.trans hMY'
        _ = _ := by ring)
  have small : ∀ q : ℂ, KlBd α β M (M * Y) (fun z => (z : ℂ) ^ q) →
      KlBd α β (M / Y) (M / Y) (fun z => klN q (z ^ 2) - 1) →
      KlBd α β (M ^ 2 / Y) (2 * M ^ 2) (fun z => (z : ℂ) ^ q * (klN q (z ^ 2) - 1)) := fun q ha hb =>
    (ha.mul hb hM0.le (by positivity)).mono (le_of_eq (by ring)) (by
      calc _ ≤ M * M + M * Y * (M / Y) := by gcongr
        _ = _ := by field_simp; ring)
  have lin : ∀ q : ℂ, KlBd α β M (M / Y) (fun z => klN q (z ^ 2)) →
      KlBd α β (M ^ 2) (2 * M ^ 2) (fun z => (z : ℂ) * klN q (z ^ 2)) := fun q hb =>
    (hid.mul hb hM0.le hM0.le).mono (by rw [sq]) (by
      calc _ ≤ M * M + M * M := by gcongr
        _ = _ := by ring)
  have mid : ∀ q : ℂ, KlBd α β M (M / Y) (fun z => klN q (z ^ 2)) → KlBd α β M M (fun z => klN q (z ^ 2)) :=
    fun q hb => hb.mono le_rfl hMY
  have M2 : 0 ≤ M ^ 2 := by positivity
  -- the four pieces
  obtain ⟨d1, d1'⟩ := norm_klw_le (small _ a2 c2) (full _ a3 b3) (by positivity) (by positivity) hX hZ
  obtain ⟨d2, d2'⟩ := norm_klw_le a2 (small _ a3 c3) hM0.le (by positivity) hX hZ
  obtain ⟨d3, d3'⟩ := norm_klw_le (lin _ b1) (mid _ b3) (by positivity) (by positivity) hX hZ
  obtain ⟨d4, d4'⟩ := norm_klw_le (mid _ b2) (lin _ b4) hM0.le hM0.le hX hZ
  obtain ⟨d5, d5'⟩ := norm_klw_le (full _ a1 b1) (full _ a4 b4) (by positivity) (by positivity) hX hZ
  have hp0 : p ≠ 0 := by intro e; rw [hY, e, zero_im, abs_zero] at hi; norm_num at hi
  have hp1 : 1 - p ≠ 0 := by
    intro e; have := congrArg im e; rw [zero_im] at this; rw [← i3, this, abs_zero] at hi; norm_num at hi
  have hni : ∀ n : ℤ, p ≠ n := fun n e => by
    rw [hY, e, intCast_im, abs_zero] at hi; norm_num at hi
  have hcc := klc_mul hp0 hp1 hni
  -- the powers
  have s1 : ∀ t : ℝ, (t : ℂ) ≠ 0 → (t : ℂ) ^ p = (t : ℂ) ^ (p - 1) * t := fun t ht => by
    rw [cpow_sub _ _ ht, cpow_one]; field_simp
  have s2 : ∀ t : ℝ, (t : ℂ) ≠ 0 → (t : ℂ) ^ (1 - p) = (t : ℂ) ^ (-p) * t := fun t ht => by
    rw [show 1 - p = -p + 1 by ring, cpow_add _ _ ht, cpow_one]
  have key : 4 * klG (2 * X) (2 * Z) p - klMain X Z p =
      klw (fun z => (z : ℂ) ^ (-p) * (klN (-p) (z ^ 2) - 1)) (fun z => (z : ℂ) ^ (p - 1) * klN (p - 1) (z ^ 2)) X Z +
      klw (fun z => (z : ℂ) ^ (-p)) (fun z => (z : ℂ) ^ (p - 1) * (klN (p - 1) (z ^ 2) - 1)) X Z -
      klc p * ((X : ℂ) ^ (p - 1) * (Z : ℂ) ^ (p - 1) *
        klw (fun z => (z : ℂ) * klN p (z ^ 2)) (fun z => klN (p - 1) (z ^ 2)) X Z) -
      klc (1 - p) * ((X : ℂ) ^ (-p) * (Z : ℂ) ^ (-p) *
        klw (fun z => klN (-p) (z ^ 2)) (fun z => (z : ℂ) * klN (1 - p) (z ^ 2)) X Z) +
      (p * (1 - p))⁻¹ * klw (fun z => (z : ℂ) ^ p * klN p (z ^ 2))
        (fun z => (z : ℂ) ^ (1 - p) * klN (1 - p) (z ^ 2)) X Z := by
    rw [klG, klK_expansion hi X, klK_expansion hi Z, klK_expansion (by rw [i3]; exact hi) X,
      klK_expansion (by rw [i3]; exact hi) Z, ← hcc, show -(1 - p) = p - 1 by ring]
    simp only [klw, klMain]
    rw [s1 X hXc, s1 Z hZc, s2 X hXc, s2 Z hZc]
    ring
  have n1 := a3.1 X hX
  have n2 := a3.1 Z hZ
  have n3 := a2.1 X hX
  have n4 := a2.1 Z hZ
  simp only at n1 n2 n3 n4
  have hpp : ‖(p * (1 - p))⁻¹‖ ≤ 1 / Y ^ 2 := by
    rw [norm_inv, norm_mul, one_div]
    have e1 : Y ≤ ‖p‖ := abs_im_le_norm p
    have e2 : Y ≤ ‖1 - p‖ := by rw [← i3]; exact abs_im_le_norm (1 - p)
    gcongr
    rw [sq]; gcongr
  have hM4 : M ^ 4 ≤ M ^ 5 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM3 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM5 : 0 < M ^ 5 := by positivity
  have hcp := norm_nonneg (klc p)
  have hcq := norm_nonneg (klc (1 - p))
  rw [key]
  have tri : ∀ A B C D E : ℂ, ‖A + B - C - D + E‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ + ‖E‖ := fun A B C D E => by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  constructor
  · refine (tri _ _ _ _ _).trans ?_
    rw [norm_mul (klc p), norm_mul (klc (1 - p)), norm_mul _⁻¹, norm_mul (_ * _), norm_mul (_ * _),
      norm_mul ((X : ℂ) ^ (p - 1)), norm_mul ((X : ℂ) ^ (-p))]
    calc _ ≤ 2 * (M ^ 2 / Y * M ^ 2) + 2 * (M * (M ^ 2 / Y)) + ‖klc p‖ * (M * M * (2 * (M ^ 2 * M))) +
          ‖klc (1 - p)‖ * (M * M * (2 * (M * M ^ 2))) + 1 / Y ^ 2 * (2 * (M ^ 2 * M ^ 2)) := by gcongr
      _ = (2 * M ^ 4 + 2 * M ^ 3) * (1 / Y) + 2 * M ^ 5 * (‖klc p‖ + ‖klc (1 - p)‖) +
          2 * M ^ 4 * (1 / Y * (1 / Y)) := by field_simp; ring
      _ ≤ (2 * M ^ 5 + 2 * M ^ 5) * (1 / Y) + 20 * M ^ 5 * (‖klc p‖ + ‖klc (1 - p)‖) +
          2 * M ^ 5 * (1 / Y * 1) := by gcongr <;> linarith
      _ ≤ _ := by
          have : 0 ≤ M ^ 5 * (1 / Y) := by positivity
          nlinarith
  · refine (tri _ _ _ _ _).trans ?_
    rw [norm_mul (klc p), norm_mul (klc (1 - p)), norm_mul _⁻¹, norm_mul (_ * _), norm_mul (_ * _),
      norm_mul ((X : ℂ) ^ (p - 1)), norm_mul ((X : ℂ) ^ (-p))]
    set d := |X - Z| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    calc _ ≤ (M ^ 2 / Y * (2 * M ^ 2 * Y) + 2 * M ^ 2 * M ^ 2) * d + (M * (2 * M ^ 2) + M * Y * (M ^ 2 / Y)) * d +
          ‖klc p‖ * (M * M * ((M ^ 2 * M + 2 * M ^ 2 * M) * d)) +
          ‖klc (1 - p)‖ * (M * M * ((M * (2 * M ^ 2) + M * M ^ 2) * d)) +
          1 / Y ^ 2 * ((M ^ 2 * (2 * M ^ 2 * Y) + 2 * M ^ 2 * Y * M ^ 2) * d) := by gcongr
      _ = (4 * M ^ 4 + 3 * M ^ 3 + 3 * M ^ 5 * (‖klc p‖ + ‖klc (1 - p)‖) + 4 * M ^ 4 * (1 / Y)) * d := by
          field_simp; ring
      _ ≤ (4 * M ^ 5 + 3 * M ^ 5 + 20 * M ^ 5 * (‖klc p‖ + ‖klc (1 - p)‖) + 4 * M ^ 5 * 1) * d := by
          gcongr <;> linarith
      _ ≤ _ := by
          gcongr
          nlinarith

/-! ### The main term -/

/-- The leading part integrates to the Dirichlet kernel. -/
theorem integral_klMain (Y : ℝ) {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) (hne : Z ≠ X) :
    ∫ s in (0 : ℝ)..1, klMain X Z (s + Y * I) =
      ((Z - X) / (X * Z * Real.log (Z / X)) : ℝ) * (2 * I * (Real.sin (Y * Real.log (Z / X)) : ℝ)) := by
  set v := Real.log (Z / X) with hv
  have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX.ne'
  have hZc : (Z : ℂ) ≠ 0 := ofReal_ne_zero.2 hZ.ne'
  have hr : 0 < Z / X := by positivity
  have hv0 : v ≠ 0 := by
    rw [hv]; refine Real.log_ne_zero_of_pos_of_ne_one hr ?_
    intro e; rw [div_eq_one_iff_eq hX.ne'] at e; exact hne e
  have hvc : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv0
  have hexp : cexp v = Z / X := by rw [← ofReal_exp, hv, Real.exp_log hr]; push_cast; rfl
  have hlog : (v : ℂ) = Complex.log Z - Complex.log X := by
    rw [hv, Real.log_div hZ.ne' hX.ne']; push_cast; rw [ofReal_log hZ.le, ofReal_log hX.le]
  have e1 : ∀ p : ℂ, klMain X Z p = (Z : ℂ)⁻¹ * cexp (p * v) - (X : ℂ)⁻¹ * cexp (-(p * v)) := fun p => by
    rw [klMain, cpow_sub _ _ hZc, cpow_sub _ _ hXc, cpow_one, cpow_one, cpow_def_of_ne_zero hXc,
      cpow_def_of_ne_zero hZc, cpow_def_of_ne_zero hZc, cpow_def_of_ne_zero hXc, hlog,
      show p * (Complex.log Z - Complex.log X) = Complex.log X * -p + Complex.log Z * p by ring,
      show -(Complex.log X * -p + Complex.log Z * p) = Complex.log Z * -p + Complex.log X * p by ring,
      Complex.exp_add, Complex.exp_add]
    field_simp
  have i1 : ∀ c : ℂ, c ≠ 0 → ∫ s in (0 : ℝ)..1, cexp (c * s) = (cexp c - 1) / c := fun c hc => by
    rw [integral_exp_mul_complex hc]; simp
  have e2 : ∀ s : ℝ, klMain X Z (s + Y * I) = (Z : ℂ)⁻¹ * cexp (Y * v * I) * cexp (v * s) -
      (X : ℂ)⁻¹ * cexp (-(Y * v * I)) * cexp (-v * s) := fun s => by
    rw [e1, show ((s : ℂ) + Y * I) * v = Y * v * I + v * s by ring, Complex.exp_add,
      show -((Y : ℂ) * v * I + v * s) = -(Y * v * I) + -v * s by ring, Complex.exp_add]
    ring
  simp only [e2]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, i1 _ hvc, i1 _ (neg_ne_zero.2 hvc), Complex.exp_neg (v : ℂ), hexp]
  have hsin : 2 * I * ((Real.sin (Y * v) : ℝ) : ℂ) = cexp (Y * v * I) - cexp (-(Y * v * I)) := by
    rw [ofReal_sin, Complex.sin, show -((Y * v : ℝ) : ℂ) * I = -(Y * v * I) by push_cast; ring,
      show ((Y * v : ℝ) : ℂ) * I = Y * v * I by push_cast; ring]
    linear_combination (cexp (-(Y * v * I)) - cexp (Y * v * I)) * I_mul_I
  rw [hsin]
  push_cast
  field_simp
  ring

/-! ### The kernel for large `Y` -/

theorem integral_rpow_neg_le {Y : ℝ} (hY : 1 < Y) :
    ∫ s in (0 : ℝ)..1, (Y ^ (-(2 * s)) + Y ^ (-(2 * (1 - s)))) ≤ 1 / Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hc : Continuous fun s : ℝ => Y ^ (-(2 * s)) := by
    simp only [Real.rpow_def_of_pos hY0]; fun_prop
  have hc2 : Continuous fun s : ℝ => Y ^ (-(2 * (1 - s))) := hc.comp (by fun_prop : Continuous fun s : ℝ => 1 - s)
  have h1 : ∫ s in (0 : ℝ)..1, Y ^ (-(2 * s)) ≤ 1 / (2 * Real.log Y) := by
    have e : ∀ s : ℝ, Y ^ (-(2 * s)) = Real.exp (-(2 * Real.log Y) * s) := fun s => by
      rw [Real.rpow_def_of_pos hY0]; congr 1; ring
    simp only [e]
    have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.exp
      (c := -(2 * Real.log Y)) (by linarith)
    rw [h2, integral_exp, smul_eq_mul, mul_zero, Real.exp_zero, mul_one, one_div, inv_neg, neg_mul, ← mul_neg,
      neg_sub]
    have := Real.exp_pos (-(2 * Real.log Y))
    calc _ ≤ (2 * Real.log Y)⁻¹ * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have h2 : ∫ s in (0 : ℝ)..1, Y ^ (-(2 * (1 - s))) = ∫ s in (0 : ℝ)..1, Y ^ (-(2 * s)) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun s : ℝ => Y ^ (-(2 * s))) 1
    simpa using this
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), h2]
  calc _ ≤ 1 / (2 * Real.log Y) + 1 / (2 * Real.log Y) := by linarith
    _ = _ := by field_simp; norm_num

/-- **The kernel for `Y → ∞`.** -/
theorem exists_klS_asymp {x a b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ Y : ℝ, 4 ≤ Y → ∀ ξ ∈ Icc a b, ξ ≠ x →
      ‖klS Y x ξ - ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)‖ ≤ C ∧
      ‖klS Y x ξ - ((1 / π * (Real.sin (Y * Real.log (ξ / x)) / Real.log (ξ / x)) : ℝ) : ℂ)‖ * |ξ - x| ≤
        C / Real.log Y := by
  have hx : 0 < x := ha.trans_le hax
  have hb : 0 < b := hx.trans_le hxb
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_klc_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_klG_remainder (α := a / 2) (β := b / 2) (by positivity) (by linarith)
  refine ⟨C₂ * (2 + 2 * C₁) * (b * b + b * b), by positivity, fun Y hY ξ hξ hne => ?_⟩
  have hξ0 : 0 < ξ := ha.trans_le hξ.1
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  have hd : 0 < |ξ - x| := abs_pos.2 (sub_ne_zero.2 hne)
  set X := x / 2 with hX
  set Z := ξ / 2 with hZ
  have hXm : X ∈ Icc (a / 2) (b / 2) := ⟨by linarith, by linarith⟩
  have hZm : Z ∈ Icc (a / 2) (b / 2) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hX0 : 0 < X := by positivity
  have hZ0 : 0 < Z := by positivity
  have hZX : Z ≠ X := fun e => hne (by linarith)
  have eX : 2 * X = x := by ring
  have eZ : 2 * Z = ξ := by ring
  have hratio : Z / X = ξ / x := by rw [hX, hZ]; field_simp
  set v := Real.log (ξ / x) with hv
  have hv0 : v ≠ 0 := by
    rw [hv]; refine Real.log_ne_zero_of_pos_of_ne_one (by positivity) ?_
    intro e; rw [div_eq_one_iff_eq hx.ne'] at e; exact hne e
  set h : ℝ → ℝ := fun s => Y ^ (-(2 * s)) + Y ^ (-(2 * (1 - s))) with hh
  have hcY : Continuous fun s : ℝ => Y ^ (-(2 * s)) := by
    simp only [Real.rpow_def_of_pos hY0]; fun_prop
  have hhc : Continuous h := hcY.add (hcY.comp (by fun_prop : Continuous fun s : ℝ => 1 - s))
  have hcoef : ∀ s ∈ Ioc (0 : ℝ) 1, ‖klc (s + Y * I)‖ + ‖klc (1 - (s + Y * I))‖ ≤ C₁ * h s := fun s hs => by
    have r1 : ((s : ℂ) + Y * I).re = s := by simp
    have r2 : (1 - ((s : ℂ) + Y * I)).re = 1 - s := by simp
    have i1 : |((s : ℂ) + Y * I).im| = Y := by simp [abs_of_pos hY0]
    have i2 : |(1 - ((s : ℂ) + Y * I)).im| = Y := by simp [abs_of_pos hY0]
    have b1 := h₁ (s + Y * I) (by rw [r1]; exact hs.1.le) (by rw [r1]; exact hs.2) (by rw [i1]; exact hY)
    have b2 := h₁ (1 - (s + Y * I)) (by rw [r2]; linarith [hs.2]) (by rw [r2]; linarith [hs.1])
      (by rw [i2]; exact hY)
    rw [r1, i1] at b1
    rw [r2, i2] at b2
    simp only [hh]; linarith
  have hrem : ∀ s ∈ Ioc (0 : ℝ) 1, 1 / |((s : ℂ) + Y * I).im| = 1 / Y ∧ _ := fun s hs =>
    ⟨by simp [abs_of_pos hY0], h₂ (s + Y * I) (by simpa using hs.1.le) (by simpa using hs.2)
      (by simp [abs_of_pos hY0]; linarith) X hXm Z hZm⟩
  simp only [eX, eZ] at hrem
  set R : ℝ → ℂ := fun s => 4 * klG x ξ (s + Y * I) - klMain X Z (s + Y * I) with hR
  have hh1 := integral_rpow_neg_le (by linarith : 1 < Y)
  have hYL : 1 / Y ≤ 1 / Real.log Y := by
    gcongr; linarith [Real.log_le_sub_one_of_pos hY0]
  have B1 : ‖∫ s in (0 : ℝ)..1, R s‖ ≤ C₂ * (1 + C₁) / Real.log Y := by
    have hb1 : ‖∫ s in (0 : ℝ)..1, R s‖ ≤ ∫ s in (0 : ℝ)..1, C₂ * (1 / Y + C₁ * h s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun s hs => ?_)
        (by apply Continuous.intervalIntegrable; fun_prop)
      obtain ⟨e, r, -⟩ := hrem s hs
      rw [e] at r
      refine r.trans ?_
      have := hcoef s hs
      gcongr
    refine hb1.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (by simp) ((hhc.const_mul C₁).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, one_smul]
    calc _ ≤ C₂ * (1 / Real.log Y + C₁ * (1 / Real.log Y)) := by gcongr
      _ = _ := by ring
  have B2 : ‖∫ s in (0 : ℝ)..1, R s‖ ≤ C₂ * (1 + 2 * C₁) * |X - Z| := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := R)
      (C := C₂ * (1 + 2 * C₁) * |X - Z|) (fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        obtain ⟨-, -, r⟩ := hrem s hs
        refine r.trans ?_
        have h4 := hcoef s hs
        have h5 : h s ≤ 2 := by
          have p1 : Y ^ (-(2 * s)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hs.1])
          have p2 : Y ^ (-(2 * (1 - s))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hs.2])
          simp only [hh]; linarith
        gcongr
        nlinarith)
    simpa using h3
  -- the identity
  have hGc : Continuous fun s : ℝ => klG x ξ (s + Y * I) :=
    (differentiable_klG hx hξ0).continuous.comp (by fun_prop)
  have hXc : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX0.ne'
  have hZc : (Z : ℂ) ≠ 0 := ofReal_ne_zero.2 hZ0.ne'
  have hMc : Continuous fun s : ℝ => klMain X Z (s + Y * I) := by
    unfold klMain
    exact (((by fun_prop : Continuous fun s : ℝ => -((s : ℂ) + Y * I)).const_cpow (Or.inl hXc)).mul
      ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) + Y * I - 1).const_cpow (Or.inl hZc))).sub
      (((by fun_prop : Continuous fun s : ℝ => -((s : ℂ) + Y * I)).const_cpow (Or.inl hZc)).mul
      ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) + Y * I - 1).const_cpow (Or.inl hXc)))
  have hint : ∫ s in (0 : ℝ)..1, R s =
      4 * (∫ s in (0 : ℝ)..1, klG x ξ (s + Y * I)) - ∫ s in (0 : ℝ)..1, klMain X Z (s + Y * I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_sub ((hGc.const_mul 4).intervalIntegrable _ _) (hMc.intervalIntegrable _ _)
  have hS := klS_eq Y hx hξ0
  rw [integral_klMain Y hX0 hZ0 hZX, hratio, ← hv] at hint
  set D := klS Y x ξ - ((1 / π * (Real.sin (Y * v) / v) : ℝ) : ℂ) with hD
  have hid : D * (ξ - x) = -(I / (4 * π)) * (x * ξ) * ∫ s in (0 : ℝ)..1, R s := by
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hξc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ0.ne'
    have hvc : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv0
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h6 : klS Y x ξ * (ξ - x) = x * ξ * (-(I / π) * ∫ s in (0 : ℝ)..1, klG x ξ (s + Y * I)) := by
      rw [← hS]; field_simp
    rw [hint, hD, sub_mul, h6]
    have e1 : (X : ℂ) = x / 2 := by rw [hX]; push_cast; rfl
    have e2 : (Z : ℂ) = ξ / 2 := by rw [hZ]; push_cast; rfl
    push_cast
    rw [e1, e2]
    field_simp
    linear_combination (-(4 : ℂ) * (ξ - x) * Complex.sin (Y * v)) * I_sq
  have hn := congrArg norm hid
  have hc4 : ‖-(I / (4 * (π : ℂ)))‖ ≤ 1 := by
    rw [norm_neg, norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      RCLike.norm_ofNat, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [norm_mul, norm_mul, norm_mul, ← ofReal_sub, ← ofReal_mul, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : 0 ≤ x * ξ)] at hn
  have hxξ : x * ξ ≤ b * b := mul_le_mul hxb hξ.2 hξ0.le hb.le
  have hbb : 0 < b * b := by positivity
  have F : ∀ B : ℝ, ‖∫ s in (0 : ℝ)..1, R s‖ ≤ B → ‖D‖ * |ξ - x| ≤ b * b * B := fun B hB => by
    rw [hn]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
    calc _ ≤ 1 * (b * b) * B := by gcongr
      _ = _ := by ring
  constructor
  · have h7 := F _ B2
    have e3 : |X - Z| = |ξ - x| / 2 := by
      rw [hX, hZ, ← sub_div, abs_div, abs_two, abs_sub_comm]
    rw [e3] at h7
    have h8 : ‖D‖ * |ξ - x| ≤ (b * b * (C₂ * (1 + 2 * C₁)) / 2) * |ξ - x| := h7.trans (le_of_eq (by ring))
    refine (le_of_mul_le_mul_right h8 hd).trans ?_
    have k1 : 0 < C₂ * (b * b) := by positivity
    have k2 : 0 < C₂ * C₁ * (b * b) := by positivity
    nlinarith
  · refine (F _ B1).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have k1 : 0 < C₂ * (b * b) := by positivity
    have k2 : 0 < C₂ * C₁ * (b * b) := by positivity
    nlinarith

end Azurite.DLMF
