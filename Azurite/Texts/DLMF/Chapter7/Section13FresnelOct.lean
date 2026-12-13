/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13FresnelLoc

@[expose] public section

/-!
# §7.13(iii): the zeros of the Fresnel integrals in the octant `0 < ph z < π/4`

`C(z)/z` and `S(z)/z³` have:
- no zeros on the diagonal (`cos(iπt²s²) = cosh(πt²s²)`, `sin(iπt²s²) = i sinh(πt²s²)`);
- only simple zeros in the open first quadrant (`C′ = cos(πz²/2)`, `S′ = sin(πz²/2)`).

The `2N` zeros of the square therefore split into `N` with `ℑz < ℜz` and `N` with `ℑz > ℜz`
(`fresnelC_card`, `fresnelS_card`).
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem fresnelC_eq_mul (z : ℂ) :
    fresnelC z = (∫ s in (0 : ℝ)..1, Complex.cos (π / 2 * (z * s) ^ 2)) * z := by
  rw [fresnelC, intervalIntegral.integral_mul_const]

theorem fresnelS_eq_mul (z : ℂ) :
    fresnelS z = (∫ s in (0 : ℝ)..1, Complex.sin (π / 2 * (z * s) ^ 2)) * z := by
  rw [fresnelS, intervalIntegral.integral_mul_const]

theorem diag_sq (t s : ℝ) :
    (π : ℂ) / 2 * (((t : ℂ) + t * I) * s) ^ 2 = ((π * t ^ 2 * s ^ 2 : ℝ) : ℂ) * I := by
  push_cast; linear_combination (π / 2 * t ^ 2 * s ^ 2 : ℂ) * I_sq

theorem diag_ne_zero {t : ℝ} (ht : 0 < t) : (t : ℂ) + t * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

theorem fresCDiv_diag {t : ℝ} (ht : 0 < t) : fresCDiv ((t : ℂ) + t * I) ≠ 0 := by
  rw [fresCDiv_of_ne (diag_ne_zero ht), fresnelC_eq_mul, mul_div_cancel_right₀ _ (diag_ne_zero ht)]
  have e : ∀ s : ℝ, Complex.cos (π / 2 * (((t : ℂ) + t * I) * s) ^ 2) =
      ((Real.cosh (π * t ^ 2 * s ^ 2) : ℝ) : ℂ) := fun s => by
    rw [diag_sq, Complex.cos_mul_I, ofReal_cosh]
  simp only [e, intervalIntegral.integral_ofReal]
  refine ofReal_ne_zero.2 (intervalIntegral.intervalIntegral_pos_of_pos_on ?_
    (fun s _ => Real.cosh_pos _) one_pos).ne'
  exact (by fun_prop : Continuous fun s : ℝ => Real.cosh (π * t ^ 2 * s ^ 2)).intervalIntegrable _ _

theorem fresSDiv_diag {t : ℝ} (ht : 0 < t) : fresSDiv ((t : ℂ) + t * I) ≠ 0 := by
  have h0 := diag_ne_zero ht
  rw [fresSDiv_of_ne h0, fresnelS_eq_mul]
  have e : ∀ s : ℝ, Complex.sin (π / 2 * (((t : ℂ) + t * I) * s) ^ 2) =
      ((Real.sinh (π * t ^ 2 * s ^ 2) : ℝ) : ℂ) * I := fun s => by
    rw [diag_sq, Complex.sin_mul_I, ofReal_sinh]
  simp only [e, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hpos : 0 < ∫ s in (0 : ℝ)..1, Real.sinh (π * t ^ 2 * s ^ 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) one_pos
    · exact (by fun_prop : Continuous fun s : ℝ => Real.sinh (π * t ^ 2 * s ^ 2)).intervalIntegrable
        _ _
    · exact Real.sinh_pos_iff.2 (by have := hs.1; positivity)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hpos.ne') I_ne_zero) h0)
    (pow_ne_zero 3 h0)

theorem im_sq_pos {u : ℂ} (h1 : 0 < u.re) (h2 : 0 < u.im) : (u ^ 2).im ≠ 0 := by
  rw [sq, mul_im]; nlinarith

theorem cos_half_sq_ne_zero {u : ℂ} (h1 : 0 < u.re) (h2 : 0 < u.im) :
    Complex.cos (π / 2 * u ^ 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : u ^ 2 = ((2 * k + 1 : ℤ) : ℂ) := by
    push_cast; field_simp at hk ⊢; linear_combination hk
  exact im_sq_pos h1 h2 (by rw [this]; simp)

theorem sin_half_sq_ne_zero {u : ℂ} (h1 : 0 < u.re) (h2 : 0 < u.im) :
    Complex.sin (π / 2 * u ^ 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : u ^ 2 = ((2 * k : ℤ) : ℂ) := by
    push_cast; field_simp at hk ⊢; linear_combination hk
  exact im_sq_pos h1 h2 (by rw [this]; simp)

theorem analyticOrderAt_fresCDiv {u : ℂ} (h1 : 0 < u.re) (h2 : 0 < u.im) (hu : fresCDiv u = 0) :
    analyticOrderAt fresCDiv u = 1 := by
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
  have hC : fresnelC u = 0 := by
    rw [fresCDiv_of_ne hu0] at hu; exact (div_eq_zero_iff.1 hu).resolve_right hu0
  have hev : fresCDiv =ᶠ[𝓝 u] fun z => fresnelC z / z := by
    filter_upwards [isOpen_ne.mem_nhds hu0] with z hz
    exact fresCDiv_of_ne hz
  have hd : HasDerivAt (fun z => fresnelC z / z) (Complex.cos (π / 2 * u ^ 2) / u) u := by
    refine ((hasDerivAt_fresnelC u).div (hasDerivAt_id u) hu0).congr_deriv ?_
    simp only [hC, id, mul_one, sub_zero]
    field_simp
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (differentiable_fresCDiv.analyticAt u) hu ?_
  rw [hev.deriv_eq, hd.deriv]
  exact div_ne_zero (cos_half_sq_ne_zero h1 h2) hu0

theorem analyticOrderAt_fresSDiv {u : ℂ} (h1 : 0 < u.re) (h2 : 0 < u.im) (hu : fresSDiv u = 0) :
    analyticOrderAt fresSDiv u = 1 := by
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
  have hS : fresnelS u = 0 := by
    rw [fresSDiv_of_ne hu0] at hu; exact (div_eq_zero_iff.1 hu).resolve_right (pow_ne_zero 3 hu0)
  have hev : fresSDiv =ᶠ[𝓝 u] fun z => fresnelS z / z ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hu0] with z hz
    exact fresSDiv_of_ne hz
  have hd : HasDerivAt (fun z => fresnelS z / z ^ 3) (Complex.sin (π / 2 * u ^ 2) / u ^ 3) u := by
    refine ((hasDerivAt_fresnelS u).div (hasDerivAt_pow 3 u) (pow_ne_zero 3 hu0)).congr_deriv ?_
    simp only [hS, zero_mul, sub_zero]
    field_simp
  refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (differentiable_fresSDiv.analyticAt u) hu ?_
  rw [hev.deriv_eq, hd.deriv]
  exact div_ne_zero (sin_half_sq_ne_zero h1 h2) (pow_ne_zero 3 hu0)

/-- **Octant count (generic)**: if `F` has `2N` zeros (with multiplicity) in `(0, X)²`, all simple,
none on the diagonal, and `F(iū) = conj F(u)`, then exactly `N` of them have `ℑu < ℜu`. -/
theorem octant_card {F G : ℂ → ℂ} {X : ℝ} {N : ℕ}
    (hW : ∃ W : Finset ℂ, (∀ u, u ∈ W ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X) ∧ F u = 0) ∧
      (∀ u ∈ W, analyticOrderAt F u ≠ ⊤) ∧
      ((∑ u ∈ W, (analyticOrderAt F u).toNat : ℕ) : ℝ) = 2 * N)
    (hord : ∀ u, 0 < u.re → 0 < u.im → F u = 0 → analyticOrderAt F u = 1)
    (hFG : ∀ u, u ≠ 0 → (F u = 0 ↔ G u = 0))
    (hdiag : ∀ t : ℝ, 0 < t → F ((t : ℂ) + t * I) ≠ 0)
    (hrefl : ∀ u, F (I * conj u) = conj (F u)) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X ∧ u.im < u.re) ∧ G u = 0) ∧
      (Z.card : ℝ) = N := by
  classical
  obtain ⟨W, hW, -, hsum⟩ := hW
  have hord' : ((∑ u ∈ W, (analyticOrderAt F u).toNat : ℕ) : ℝ) = W.card := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hW u).1 hu
    rw [hord u h1.1 h2.1 h3]
    simp
  rw [hord'] at hsum
  have hne0 : ∀ u ∈ W, u ≠ 0 := fun u hu h => by
    have := ((hW u).1 hu).1.1.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hdiag' : ∀ u ∈ W, u.re ≠ u.im := fun u hu hd => by
    obtain ⟨⟨h1, -⟩, h3⟩ := (hW u).1 hu
    have e : u = (u.re : ℂ) + u.re * I := Complex.ext (by simp) (by simp [hd])
    rw [e] at h3
    exact hdiag u.re h1.1 h3
  set refl : ℂ → ℂ := fun u => I * conj u
  have hrefl_re : ∀ u, (refl u).re = u.im := fun u => by simp [refl]
  have hrefl_im : ∀ u, (refl u).im = u.re := fun u => by simp [refl]
  have hrefl_mem : ∀ u ∈ W, refl u ∈ W := fun u hu => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hW u).1 hu
    refine (hW _).2 ⟨⟨by rw [hrefl_re]; exact h2, by rw [hrefl_im]; exact h1⟩, ?_⟩
    simp only [refl]
    rw [hrefl, h3, map_zero]
  have hinv : ∀ u, refl (refl u) = u := fun u => by
    simp only [refl, map_mul, Complex.conj_I, Complex.conj_conj]
    linear_combination (-u) * I_sq
  set Z := W.filter fun u => u.im < u.re
  refine ⟨Z, fun u => ?_, ?_⟩
  · simp only [Z, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hlt⟩
      exact ⟨⟨((hW u).1 hu).1.1, ((hW u).1 hu).1.2, hlt⟩,
        (hFG u (hne0 u hu)).1 ((hW u).1 hu).2⟩
    · rintro ⟨⟨h1, h2, hlt⟩, h3⟩
      have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1.1
      exact ⟨(hW u).2 ⟨⟨h1, h2⟩, (hFG u hu0).2 h3⟩, hlt⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := W) (fun u : ℂ => u.im < u.re)
    have hcard : (W.filter fun u => ¬ u.im < u.re).card = Z.card := by
      refine Finset.card_bij (fun u _ => refl u) (fun u hu => ?_) (fun a _ b _ h => ?_)
        (fun b hb => ?_)
      · simp only [Z, Finset.mem_filter, not_lt] at hu ⊢
        refine ⟨hrefl_mem u hu.1, ?_⟩
        rw [hrefl_re, hrefl_im]
        exact lt_of_le_of_ne hu.2 (hdiag' u hu.1)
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

/-- **Octant count for `C`**: for large `N`, exactly `N` zeros of `C` in `(0, X)²`, `X² = 4N + 1`,
have `ℑz < ℜz`. -/
theorem fresnelC_card : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔
    (u.re ∈ Ioo 0 √(4 * N + 1) ∧ u.im ∈ Ioo 0 √(4 * N + 1) ∧ u.im < u.re) ∧ fresnelC u = 0) ∧
      (Z.card : ℝ) = N := by
  obtain ⟨N₀, h⟩ := fresnelC_count
  refine ⟨N₀, fun N hN => octant_card (h N hN) (fun u h1 h2 hu => analyticOrderAt_fresCDiv h1 h2 hu)
    (fun u hu => ?_) (fun t ht => fresCDiv_diag ht) fresCDiv_reflect⟩
  rw [fresCDiv_of_ne hu, div_eq_zero_iff, or_iff_left hu]

/-- **Octant count for `S`**: for large `N`, exactly `N` zeros of `S` in `(0, X)²`, `X² = 4N + 2`,
have `ℑz < ℜz`. -/
theorem fresnelS_card : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔
    (u.re ∈ Ioo 0 √(4 * N + 2) ∧ u.im ∈ Ioo 0 √(4 * N + 2) ∧ u.im < u.re) ∧ fresnelS u = 0) ∧
      (Z.card : ℝ) = N := by
  obtain ⟨N₀, h⟩ := fresnelS_count
  refine ⟨N₀, fun N hN => octant_card (h N hN) (fun u h1 h2 hu => analyticOrderAt_fresSDiv h1 h2 hu)
    (fun u hu => ?_) (fun t ht => fresSDiv_diag ht) fresSDiv_reflect⟩
  rw [fresSDiv_of_ne hu, div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hu)]

end Azurite.DLMF
