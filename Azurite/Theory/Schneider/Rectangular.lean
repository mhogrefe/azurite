/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.Injective
public import Azurite.Theory.Schneider.CubicPeriod
public import Azurite.Theory.Chudnovsky.PeriodRho

@[expose] public section

/-!
# Rectangular lattices `ℤ + itℤ`: the invariants as AGM values

For `t > 0`, `L = rect ht` with periods `1` and `it`, and `e₁ = ℘(1/2)`, `e₂ = ℘((1 + it)/2)`,
`e₃ = ℘(it/2)`:

* the three values are real (`weierstrassP_half₁`, `…₂`, `…₃`), distinct (`℘` and `℘′`
  determine the point modulo the lattice) and roots of `4x³ − g₂x − g₃`, so `e₁ + e₂ + e₃ = 0`,
  `g₂ = 4(e₁² + e₁e₂ + e₂²)`, `g₃ = 4e₁e₂e₃` (`e_sum`, `g₂_rect`, `g₃_rect`);
* `℘′` has no zero on `(0, 1/2)` and on `i(0, t/2)` (a zero is a half period), so by
  `period_integral_of_ne_zero` on both axes `e₃ < e₂ < e₁` (`e_lt`) and
  **`AGM(√(e₁ − e₂), √(e₁ − e₃)) = π`**, **`t · AGM(√(e₂ − e₃), √(e₁ − e₃)) = π`**
  (`AGM_real`, `AGM_imag`).
-/

namespace Azurite.Schneider

open Complex ComplexConjugate Set UpperHalfPlane MeasureTheory Azurite.Chudnovsky

/-- A point with real coordinates that are not both integers is no lattice point. -/
theorem coord_notMem (τ : ℍ) {x y : ℝ} (h : ¬ ∃ m n : ℤ, x = m ∧ y = n) :
    (x : ℂ) + y * τ ∉ (pairOf τ).lattice := by
  intro hm
  obtain ⟨m, n, hmn⟩ := mem_lattice_pairOf.mp hm
  have e : ((m : ℂ) + (n : ℂ) * τ) = ((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * τ := by push_cast; rfl
  rw [e] at hmn
  have hA := congrArg (coA τ) hmn
  have hB := congrArg (coB τ) hmn
  rw [coA_add_mul, coA_add_mul] at hA
  rw [coB_add_mul, coB_add_mul] at hB
  exact h ⟨m, n, hA, hB⟩

theorem half_ne_int (m : ℤ) : (1 / 2 : ℝ) ≠ m := by
  intro h
  have h2 : (2 * m : ℝ) = 1 := by linarith
  have h2' : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- `℘′` vanishes at a half period. -/
theorem derivWeierstrassP_eq_zero_of_two_mul_mem (L : PeriodPair) {h : ℂ}
    (h2 : 2 * h ∈ L.lattice) : L.derivWeierstrassP h = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
  have e : h - ((⟨2 * h, h2⟩ : L.lattice) : ℂ) = -h := by show h - 2 * h = -h; ring
  rw [e, L.derivWeierstrassP_neg] at h1
  have : 2 * L.derivWeierstrassP h = 0 := by linear_combination -h1
  simpa using this

/-- The value of `℘` at a half period is a root of the cubic. -/
theorem cubic_half (L : PeriodPair) {h : ℂ} (hh : h ∉ L.lattice) (h2 : 2 * h ∈ L.lattice) :
    4 * L.weierstrassP h ^ 3 - L.g₂ * L.weierstrassP h - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq h hh
  rw [derivWeierstrassP_eq_zero_of_two_mul_mem L h2] at this
  linear_combination -this

variable {t : ℝ} (ht : 0 < t)

/-- `τ = it`. -/
noncomputable def rectTau (ht : 0 < t) : ℍ := ⟨(t : ℂ) * Complex.I, by simpa using ht⟩

@[simp] theorem coe_rectTau : ((rectTau ht : ℍ) : ℂ) = (t : ℂ) * Complex.I := rfl

/-- The period pair `(1, it)`. -/
noncomputable abbrev rect (ht : 0 < t) : PeriodPair := pairOf (rectTau ht)

theorem rect_conj : ∀ l ∈ (rect ht).lattice, conj l ∈ (rect ht).lattice := fun l hl => by
  refine conj_mem_lattice (rect ht) ?_ ?_ hl
  · rw [pairOf_ω₁, map_one]
    exact (rect ht).ω₁_mem_lattice
  · have : conj (rect ht).ω₂ = -(rect ht).ω₂ := by
      rw [pairOf_ω₂, coe_rectTau, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [this]
    exact neg_mem (rect ht).ω₂_mem_lattice

theorem one_mem_rect : (1 : ℂ) ∈ (rect ht).lattice := by
  simpa using (rect ht).ω₁_mem_lattice

theorem tau_mem_rect : (t : ℂ) * Complex.I ∈ (rect ht).lattice := by
  simpa using (rect ht).ω₂_mem_lattice

/-- The points `a/2 + (b/2)·it` with `a`, `b` not both even are no lattice points. -/
theorem half_notMem {a b : ℤ} (hab : ¬ (2 ∣ a ∧ 2 ∣ b)) :
    (a : ℂ) / 2 + (b : ℂ) / 2 * ((t : ℂ) * Complex.I) ∉ (rect ht).lattice := by
  have e : (a : ℂ) / 2 + (b : ℂ) / 2 * ((t : ℂ) * Complex.I)
      = ((a / 2 : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) * (rectTau ht : ℍ) := by
    rw [coe_rectTau]; push_cast; ring
  rw [e]
  refine coord_notMem _ ?_
  rintro ⟨m, n, hm, hn⟩
  apply hab
  constructor
  · refine ⟨m, ?_⟩
    have : (a : ℝ) = 2 * m := by linarith
    exact_mod_cast this
  · refine ⟨n, ?_⟩
    have : (b : ℝ) = 2 * n := by linarith
    exact_mod_cast this

theorem half₁_notMem : (1 / 2 : ℂ) ∉ (rect ht).lattice := by
  have := half_notMem ht (a := 1) (b := 0) (by omega)
  simpa using this

theorem half₃_notMem : (t : ℂ) * Complex.I / 2 ∉ (rect ht).lattice := by
  have := half_notMem ht (a := 0) (b := 1) (by omega)
  have e : ((0 : ℤ) : ℂ) / 2 + ((1 : ℤ) : ℂ) / 2 * ((t : ℂ) * Complex.I)
      = (t : ℂ) * Complex.I / 2 := by push_cast; ring
  rwa [e] at this

theorem half₂_notMem : (1 + (t : ℂ) * Complex.I) / 2 ∉ (rect ht).lattice := by
  have := half_notMem ht (a := 1) (b := 1) (by omega)
  have e : ((1 : ℤ) : ℂ) / 2 + ((1 : ℤ) : ℂ) / 2 * ((t : ℂ) * Complex.I)
      = (1 + (t : ℂ) * Complex.I) / 2 := by push_cast; ring
  rwa [e] at this

/-- `e₁ = ℘(1/2)`. -/
noncomputable def e1 (ht : 0 < t) : ℝ := ((rect ht).weierstrassP (1 / 2)).re

/-- `e₂ = ℘((1 + it)/2)`. -/
noncomputable def e2 (ht : 0 < t) : ℝ := ((rect ht).weierstrassP ((1 + (t : ℂ) * Complex.I) / 2)).re

/-- `e₃ = ℘(it/2)`. -/
noncomputable def e3 (ht : 0 < t) : ℝ := ((rect ht).weierstrassP ((t : ℂ) * Complex.I / 2)).re

theorem eq_ofReal_re_of_conj {w : ℂ} (h : conj w = w) : w = (w.re : ℂ) := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
  rw [hr]; simp

theorem weierstrassP_half₁ : (rect ht).weierstrassP (1 / 2) = (e1 ht : ℂ) := by
  refine eq_ofReal_re_of_conj ?_
  rw [← weierstrassP_conj (rect_conj ht)]
  have e : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [e]

theorem weierstrassP_half₃ : (rect ht).weierstrassP ((t : ℂ) * Complex.I / 2) = (e3 ht : ℂ) := by
  refine eq_ofReal_re_of_conj ?_
  rw [← weierstrassP_conj (rect_conj ht)]
  have e : conj ((t : ℂ) * Complex.I / 2) = -((t : ℂ) * Complex.I / 2) := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [e, (rect ht).weierstrassP_neg]

theorem weierstrassP_half₂ :
    (rect ht).weierstrassP ((1 + (t : ℂ) * Complex.I) / 2) = (e2 ht : ℂ) := by
  refine eq_ofReal_re_of_conj ?_
  rw [← weierstrassP_conj (rect_conj ht)]
  have e : conj ((1 + (t : ℂ) * Complex.I) / 2)
      = (1 + (t : ℂ) * Complex.I) / 2
        - ((⟨(t : ℂ) * Complex.I, tau_mem_rect ht⟩ : (rect ht).lattice) : ℂ) := by
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    ring
  rw [e, (rect ht).weierstrassP_sub_coe]

theorem cubic₁ : 4 * (e1 ht : ℂ) ^ 3 - (rect ht).g₂ * e1 ht - (rect ht).g₃ = 0 := by
  rw [← weierstrassP_half₁]
  refine cubic_half _ (half₁_notMem ht) ?_
  have : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  rw [this]; exact one_mem_rect ht

theorem cubic₃ : 4 * (e3 ht : ℂ) ^ 3 - (rect ht).g₂ * e3 ht - (rect ht).g₃ = 0 := by
  rw [← weierstrassP_half₃]
  refine cubic_half _ (half₃_notMem ht) ?_
  have : (2 : ℂ) * ((t : ℂ) * Complex.I / 2) = (t : ℂ) * Complex.I := by ring
  rw [this]; exact tau_mem_rect ht

theorem cubic₂ : 4 * (e2 ht : ℂ) ^ 3 - (rect ht).g₂ * e2 ht - (rect ht).g₃ = 0 := by
  rw [← weierstrassP_half₂]
  refine cubic_half _ (half₂_notMem ht) ?_
  have : (2 : ℂ) * ((1 + (t : ℂ) * Complex.I) / 2) = 1 + (t : ℂ) * Complex.I := by ring
  rw [this]; exact add_mem (one_mem_rect ht) (tau_mem_rect ht)

theorem deriv_half₁ : (rect ht).derivWeierstrassP (1 / 2) = 0 :=
  derivWeierstrassP_eq_zero_of_two_mul_mem _ (by
    have : (2 : ℂ) * (1 / 2) = 1 := by norm_num
    rw [this]; exact one_mem_rect ht)

theorem deriv_half₃ : (rect ht).derivWeierstrassP ((t : ℂ) * Complex.I / 2) = 0 :=
  derivWeierstrassP_eq_zero_of_two_mul_mem _ (by
    have : (2 : ℂ) * ((t : ℂ) * Complex.I / 2) = (t : ℂ) * Complex.I := by ring
    rw [this]; exact tau_mem_rect ht)

theorem deriv_half₂ : (rect ht).derivWeierstrassP ((1 + (t : ℂ) * Complex.I) / 2) = 0 :=
  derivWeierstrassP_eq_zero_of_two_mul_mem _ (by
    have : (2 : ℂ) * ((1 + (t : ℂ) * Complex.I) / 2) = 1 + (t : ℂ) * Complex.I := by ring
    rw [this]; exact add_mem (one_mem_rect ht) (tau_mem_rect ht))

theorem e1_ne_e3 : e1 ht ≠ e3 ht := by
  intro h
  have := sub_mem_lattice_of_eq (rect ht) (half₁_notMem ht) (half₃_notMem ht)
    (by rw [weierstrassP_half₁, weierstrassP_half₃, h]) (by rw [deriv_half₁, deriv_half₃])
  have hn := half_notMem ht (a := 1) (b := -1) (by omega)
  apply hn
  convert this using 1
  push_cast; ring

theorem e1_ne_e2 : e1 ht ≠ e2 ht := by
  intro h
  have := sub_mem_lattice_of_eq (rect ht) (half₁_notMem ht) (half₂_notMem ht)
    (by rw [weierstrassP_half₁, weierstrassP_half₂, h]) (by rw [deriv_half₁, deriv_half₂])
  have hn := half_notMem ht (a := 0) (b := -1) (by omega)
  apply hn
  convert this using 1
  push_cast; ring

theorem e2_ne_e3 : e2 ht ≠ e3 ht := by
  intro h
  have := sub_mem_lattice_of_eq (rect ht) (half₂_notMem ht) (half₃_notMem ht)
    (by rw [weierstrassP_half₂, weierstrassP_half₃, h]) (by rw [deriv_half₂, deriv_half₃])
  have hn := half_notMem ht (a := 1) (b := 0) (by omega)
  apply hn
  convert this using 1
  push_cast; ring

/-- **`g₂ = 4(e₁² + e₁e₂ + e₂²)`.** -/
theorem g₂_rect :
    (rect ht).g₂ = ((4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) : ℝ) : ℂ) := by
  have h12 : (e1 ht : ℂ) - e2 ht ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e1_ne_e2 ht)
  apply mul_left_cancel₀ h12
  push_cast
  linear_combination cubic₂ ht - cubic₁ ht

/-- **`e₁ + e₂ + e₃ = 0`.** -/
theorem e_sum : e1 ht + e2 ht + e3 ht = 0 := by
  have h12 : (e1 ht : ℂ) - e2 ht ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e1_ne_e2 ht)
  have h13 : (e1 ht : ℂ) - e3 ht ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e1_ne_e3 ht)
  have h23 : (e2 ht : ℂ) - e3 ht ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e2_ne_e3 ht)
  have hg := g₂_rect ht
  have key : ((e1 ht : ℂ) - e3 ht) * (((e2 ht : ℂ) - e3 ht)
      * ((e1 ht : ℂ) + e2 ht + e3 ht)) = 0 := by
    have h3 := cubic₃ ht
    have h1 := cubic₁ ht
    rw [hg] at h1 h3
    push_cast at h1 h3
    linear_combination (-1 / 4 : ℂ) * (h1 - h3)
  have := (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h13)).resolve_left h23
  exact_mod_cast this

/-- **`g₃ = 4e₁e₂e₃`.** -/
theorem g₃_rect : (rect ht).g₃ = ((4 * e1 ht * e2 ht * e3 ht : ℝ) : ℂ) := by
  have h1 := cubic₁ ht
  rw [g₂_rect ht] at h1
  have hs : (e3 ht : ℂ) = -e1 ht - e2 ht := by
    have := e_sum ht
    have h' : ((e1 ht + e2 ht + e3 ht : ℝ) : ℂ) = 0 := by rw [this]; simp
    push_cast at h'
    linear_combination h'
  push_cast at h1 ⊢
  rw [hs]
  linear_combination -h1

/-- The cubic factors. -/
theorem cubic_factor (y : ℝ) :
    4 * y ^ 3 - 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) * y - 4 * e1 ht * e2 ht * e3 ht
      = 4 * (y - e1 ht) * (y - e2 ht) * (y - e3 ht) := by
  have hs : e3 ht = -e1 ht - e2 ht := by have := e_sum ht; linarith
  rw [hs]
  ring

theorem real_notMem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : (1 : ℂ) * x ∉ (rect ht).lattice :=
  real_notMem_lattice _ hx

theorem imag_notMem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) t) : Complex.I * x ∉ (rect ht).lattice := by
  have e : Complex.I * x = ((0 : ℝ) : ℂ) + ((x / t : ℝ) : ℂ) * (rectTau ht : ℍ) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [coe_rectTau, Complex.ofReal_zero, zero_add, Complex.ofReal_div, div_mul_eq_mul_div,
      eq_div_iff ht0]
    ring
  rw [e]
  refine coord_notMem _ ?_
  rintro ⟨m, n, -, hn⟩
  have h0 : 0 < x / t := div_pos hx.1 ht
  have h1 : x / t < 1 := (div_lt_one ht).mpr hx.2
  rw [hn] at h0 h1
  have h0' : (0 : ℤ) < n := by exact_mod_cast h0
  have h1' : n < (1 : ℤ) := by exact_mod_cast h1
  omega

theorem hvc_one : conj (1 : ℂ) = 1 ∨ conj (1 : ℂ) = -1 := Or.inl (map_one _)

theorem hvc_I : conj Complex.I = Complex.I ∨ conj Complex.I = -Complex.I :=
  Or.inr Complex.conj_I

/-- The differential equation on the real axis. -/
theorem ode_real {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    axQ (rect ht) 1 x ^ 2 = 4 * axF (rect ht) 1 x ^ 3
      - 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) * axF (rect ht) 1 x
      - 4 * e1 ht * e2 ht * e3 ht := by
  have h := axQ_sq (rect_conj ht) hvc_one (real_notMem ht hx)
  rw [g₂_rect ht, g₃_rect ht] at h
  have h' : ((axQ (rect ht) 1 x ^ 2 : ℝ) : ℂ)
      = ((4 * axF (rect ht) 1 x ^ 3
      - 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) * axF (rect ht) 1 x
      - 4 * e1 ht * e2 ht * e3 ht : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast h'

/-- The differential equation on the imaginary axis. -/
theorem ode_imag {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) t) :
    axQ (rect ht) Complex.I x ^ 2 = 4 * axF (rect ht) Complex.I x ^ 3
      - 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) * axF (rect ht) Complex.I x
      - -(4 * e1 ht * e2 ht * e3 ht) := by
  have h := axQ_sq (rect_conj ht) hvc_I (imag_notMem ht hx)
  rw [g₂_rect ht, g₃_rect ht] at h
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h6 : Complex.I ^ 6 = -1 := by
    have : Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
    rw [this, h4, Complex.I_sq, one_mul]
  rw [h4, h6] at h
  have h' : ((axQ (rect ht) Complex.I x ^ 2 : ℝ) : ℂ)
      = ((4 * axF (rect ht) Complex.I x ^ 3
      - 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) * axF (rect ht) Complex.I x
      - -(4 * e1 ht * e2 ht * e3 ht) : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast h'

theorem axF_real_half : axF (rect ht) 1 (1 / 2) = e1 ht := by
  unfold axF e1
  congr 1
  push_cast
  ring_nf

theorem axF_imag_half : axF (rect ht) Complex.I (t / 2) = -e3 ht := by
  unfold axF
  have e : Complex.I * ((t / 2 : ℝ) : ℂ) = (t : ℂ) * Complex.I / 2 := by push_cast; ring
  rw [e, weierstrassP_half₃, Complex.I_sq]
  simp

/-- `℘′` has no zero on `(0, 1/2)`. -/
theorem axQ_real_ne_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : axQ (rect ht) 1 x ≠ 0 := by
  intro h0
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have h := axQ_eq (rect_conj ht) hvc_one x
  rw [h0, one_pow, one_mul, Complex.ofReal_zero] at h
  have h2 := two_mul_mem_lattice_of_deriv_eq_zero (rect ht) (real_notMem ht hx1) h
  have hn := real_notMem ht (x := 2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply hn
  convert h2 using 1
  push_cast; ring

/-- `℘′` has no zero on `i(0, t/2)`. -/
theorem axQ_imag_ne_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (t / 2)) :
    axQ (rect ht) Complex.I x ≠ 0 := by
  intro h0
  have hx1 : x ∈ Ioo (0 : ℝ) t := ⟨hx.1, by linarith [hx.2]⟩
  have h := axQ_eq (rect_conj ht) hvc_I x
  rw [h0, Complex.ofReal_zero] at h
  have h' : (rect ht).derivWeierstrassP (Complex.I * x) = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_ne_zero 3 Complex.I_ne_zero)
    · exact h
  have h2 := two_mul_mem_lattice_of_deriv_eq_zero (rect ht) (imag_notMem ht hx1) h'
  have hn := imag_notMem ht (x := 2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply hn
  convert h2 using 1
  push_cast; ring

/-- The real axis: the cubic is positive above `e₁`, and the half-period integral. -/
theorem real_axis :
    (∀ y, e1 ht < y → 0 < 4 * (y - e1 ht) * (y - e2 ht) * (y - e3 ht)) ∧
      ∫ y in Ioi (e1 ht), (√(4 * (y - e1 ht) * (y - e2 ht) * (y - e3 ht)))⁻¹ = 1 / 2 := by
  have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨-, hcubic, hint⟩ := period_integral_of_ne_zero (f := axF (rect ht) 1)
    (q := axQ (rect ht) 1) (ℓ := 1 / 2) (e := e1 ht)
    (a := 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2)) (b := 4 * e1 ht * e2 ht * e3 ht)
    (by norm_num)
    (fun x hx => hasDerivAt_axF (real_notMem ht (hsub' hx)))
    (fun x hx => (hasDerivAt_axF (real_notMem ht (hsub hx))).continuousAt.continuousWithinAt)
    (fun x hx => (continuousAt_axQ (real_notMem ht (hsub' hx))).continuousWithinAt)
    (fun x hx => ode_real ht (hsub' hx)) (axF_real_half ht)
    (fun x hx => axQ_real_ne_zero ht hx) (axF_pole one_ne_zero)
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [← cubic_factor]; exact hcubic y hy
  · rw [← hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [cubic_factor]

/-- The imaginary axis. -/
theorem imag_axis :
    (∀ y, -e3 ht < y → 0 < 4 * (y - -e3 ht) * (y - -e2 ht) * (y - -e1 ht)) ∧
      ∫ y in Ioi (-e3 ht), (√(4 * (y - -e3 ht) * (y - -e2 ht) * (y - -e1 ht)))⁻¹ = t / 2 := by
  have hsub : Ioc (0 : ℝ) (t / 2) ⊆ Ioo 0 t := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub' : Ioo (0 : ℝ) (t / 2) ⊆ Ioo 0 t := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨-, hcubic, hint⟩ := period_integral_of_ne_zero (f := axF (rect ht) Complex.I)
    (q := axQ (rect ht) Complex.I) (ℓ := t / 2) (e := -e3 ht)
    (a := 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2)) (b := -(4 * e1 ht * e2 ht * e3 ht))
    (by positivity)
    (fun x hx => hasDerivAt_axF (imag_notMem ht (hsub' hx)))
    (fun x hx => (hasDerivAt_axF (imag_notMem ht (hsub hx))).continuousAt.continuousWithinAt)
    (fun x hx => (continuousAt_axQ (imag_notMem ht (hsub' hx))).continuousWithinAt)
    (fun x hx => ode_imag ht (hsub' hx)) (axF_imag_half ht)
    (fun x hx => axQ_imag_ne_zero ht hx) (axF_pole Complex.I_ne_zero)
  have hfac : ∀ y : ℝ, 4 * y ^ 3 - 4 * (e1 ht ^ 2 + e1 ht * e2 ht + e2 ht ^ 2) * y
      - -(4 * e1 ht * e2 ht * e3 ht) = 4 * (y - -e3 ht) * (y - -e2 ht) * (y - -e1 ht) := by
    intro y
    have hs : e3 ht = -e1 ht - e2 ht := by have := e_sum ht; linarith
    rw [hs]
    ring
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [← hfac]; exact hcubic y hy
  · rw [← hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [hfac]

/-- **`e₃ < e₂ < e₁`.** -/
theorem e_lt : e3 ht < e2 ht ∧ e2 ht < e1 ht := by
  constructor
  · by_contra hcon
    push Not at hcon
    have hlt : e2 ht < e3 ht := lt_of_le_of_ne hcon (e2_ne_e3 ht)
    have := (imag_axis ht).1 (-e2 ht) (by linarith)
    simp at this
  · by_contra hcon
    push Not at hcon
    have hlt : e1 ht < e2 ht := lt_of_le_of_ne hcon (e1_ne_e2 ht)
    have := (real_axis ht).1 (e2 ht) hlt
    simp at this

/-- **The real period: `AGM(√(e₁ − e₂), √(e₁ − e₃)) = π`.** -/
theorem AGM_real : BZ.AGM (√(e1 ht - e2 ht)) (√(e1 ht - e3 ht)) = Real.pi := by
  obtain ⟨h32, h21⟩ := e_lt ht
  have ha : 0 < √(e1 ht - e2 ht) := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < √(e1 ht - e3 ht) := Real.sqrt_pos.mpr (by linarith)
  have h := (real_axis ht).2
  rw [integral_cubic_eq_agmIntegral h21 (by linarith), BZ.agmIntegral_eq_pi_div_AGM ha hb] at h
  have hM : 0 < BZ.AGM (√(e1 ht - e2 ht)) (√(e1 ht - e3 ht)) :=
    lt_of_lt_of_le (lt_min ha hb) (BZ.min_le_AGM ha hb)
  field_simp at h
  linarith

/-- **The imaginary period: `t · AGM(√(e₂ − e₃), √(e₁ − e₃)) = π`.** -/
theorem AGM_imag : t * BZ.AGM (√(e2 ht - e3 ht)) (√(e1 ht - e3 ht)) = Real.pi := by
  obtain ⟨h32, h21⟩ := e_lt ht
  have ha : 0 < √(e2 ht - e3 ht) := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < √(e1 ht - e3 ht) := Real.sqrt_pos.mpr (by linarith)
  have h := (imag_axis ht).2
  rw [integral_cubic_eq_agmIntegral (by linarith) (by linarith)] at h
  have e1' : -e3 ht - -e2 ht = e2 ht - e3 ht := by ring
  have e2' : -e3 ht - -e1 ht = e1 ht - e3 ht := by ring
  rw [e1', e2', BZ.agmIntegral_eq_pi_div_AGM ha hb] at h
  have hM : 0 < BZ.AGM (√(e2 ht - e3 ht)) (√(e1 ht - e3 ht)) :=
    lt_of_lt_of_le (lt_min ha hb) (BZ.min_le_AGM ha hb)
  field_simp at h
  linarith

end Azurite.Schneider
