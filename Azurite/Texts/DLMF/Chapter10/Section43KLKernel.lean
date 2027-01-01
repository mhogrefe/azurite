/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43KLBound

@[expose] public section

/-!
# DLMF §10.43(v): the Kontorovich–Lebedev transform — the truncated kernel

`klS Y x ξ = (2/π²)∫₀^Y y sinh(πy)K_{iy}(x)K_{iy}(ξ)dy`, written with `klK ν ξ = K_ν(ξ)/Γ(ν)`. The recurrence
10.29.1 in `ν` gives `klK ν x · klK (−ν) ξ · (ξ−x)/(xξ) = ½(G(ν+1) − G(ν))` (`kl_christoffel`) with
`G(p) = klK p x · klK (1−p) ξ − klK (1−p) x · klK p ξ` entire. By Cauchy's theorem the kernel is an integral over
the segment `[iY, 1 + iY]` (`klS_eq`), and `norm_klS_le` bounds it uniformly in `Y`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `klK p x · klK (1−p) ξ − klK (1−p) x · klK p ξ`. -/
noncomputable def klG (x ξ : ℝ) (p : ℂ) : ℂ := klK p x * klK (1 - p) ξ - klK (1 - p) x * klK p ξ

theorem differentiable_klG {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) : Differentiable ℂ (klG x ξ) := by
  have h1 := differentiable_klK hx
  have h2 := differentiable_klK hξ
  have h3 : Differentiable ℂ fun p : ℂ => 1 - p := by fun_prop
  exact (h1.mul (h2.comp h3)).sub ((h1.comp h3).mul h2)

theorem klG_one_sub (x ξ : ℝ) (p : ℂ) : klG x ξ (1 - p) = -klG x ξ p := by
  rw [klG, klG, sub_sub_cancel]; ring

/-- The Christoffel–Darboux formula in the order. -/
theorem kl_christoffel (ν : ℂ) {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) :
    klK ν x * klK (-ν) ξ * ((ξ - x) / (x * ξ)) = 1 / 2 * (klG x ξ (1 + ν) - klG x ξ ν) := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hξ' : 0 < (ξ : ℂ).re := by simpa using hξ
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hξc : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.2 hξ.ne'
  have g1 := inv_Gamma_eq_mul_inv_Gamma_add_one ν
  have g2 := inv_Gamma_eq_mul_inv_Gamma_add_one (-ν)
  have r1 := besselK_rec ν hxc
  have r2 := besselK_rec ν hξc
  have k1 : ∀ t : ℝ, 0 < t → besselK (-ν + 1) t = besselK (ν - 1) t := fun t ht => by
    rw [show -ν + 1 = -(ν - 1) by ring, besselK_neg _ (by simpa using ht)]
  simp only [klG, klK]
  rw [show 1 - (1 + ν) = -ν by ring, show 1 - ν = -ν + 1 by ring, show 1 + ν = ν + 1 by ring, k1 x hx, k1 ξ hξ,
    besselK_neg ν hx', besselK_neg ν hξ', g1, g2]
  have e1 : besselK (ν + 1) x = besselK (ν - 1) x + 2 * ν / x * besselK ν x := by linear_combination -r1
  have e2 : besselK (ν + 1) ξ = besselK (ν - 1) ξ + 2 * ν / ξ * besselK ν ξ := by linear_combination -r2
  rw [e1, e2]
  field_simp
  ring

/-- `(2/π²)∫₀^Y y sinh(πy)K_{iy}(x)K_{iy}(ξ)dy`. -/
noncomputable def klS (Y x ξ : ℝ) : ℂ := 2 / π * ∫ y in (0 : ℝ)..Y, klK (I * y) x * klK (-(I * y)) ξ

/-- `klK (iy) x · klK (−iy) ξ = π⁻¹y sinh(πy)K_{iy}(x)K_{iy}(ξ)`. -/
theorem klK_mul_klK_neg (y : ℝ) {x ξ : ℝ} (hξ : 0 < ξ) : klK (I * y) x * klK (-(I * y)) ξ =
    ((y * Real.sinh (π * y) / π : ℝ) : ℂ) * (besselK (I * y) x * besselK (I * y) ξ) := by
  rw [klK, klK, besselK_neg _ (by simpa using hξ)]
  by_cases hy : y = 0
  · subst hy; simp
  have h := Gamma_I_mul_Gamma_neg_I_mul hy
  have h2 : (Gamma (I * y))⁻¹ * (Gamma (-(I * y)))⁻¹ = ((y * Real.sinh (π * y) / π : ℝ) : ℂ) := by
    rw [← mul_inv, h, ← ofReal_inv, inv_div]
  rw [← h2]; ring

theorem continuous_klK_line {x : ℝ} (hx : 0 < x) {c : ℝ → ℂ} (hc : Continuous c) :
    Continuous fun y : ℝ => klK (c y) x := (differentiable_klK hx).continuous.comp hc

theorem continuous_klS_integrand {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) :
    Continuous fun y : ℝ => klK (I * y) x * klK (-(I * y)) ξ :=
  (continuous_klK_line hx (by fun_prop)).mul (continuous_klK_line hξ (by fun_prop))

/-- **The kernel as an integral over `[iY, 1 + iY]`.** -/
theorem klS_eq (Y : ℝ) {x ξ : ℝ} (hx : 0 < x) (hξ : 0 < ξ) :
    klS Y x ξ * ((ξ - x) / (x * ξ)) = -(I / π) * ∫ s in (0 : ℝ)..1, klG x ξ (s + Y * I) := by
  set f : ℝ → ℂ := fun y => klK (I * y) x * klK (-(I * y)) ξ with hf
  have hfc : Continuous f := continuous_klS_integrand hx hξ
  have hG := (differentiable_klG hx hξ).continuous
  have heven : ∀ y, f (-y) = f y := fun y => by
    simp only [hf]
    rw [klK_mul_klK_neg _ hξ, klK_mul_klK_neg _ hξ]
    have e : I * ((-y : ℝ) : ℂ) = -(I * y) := by push_cast; ring
    rw [e, besselK_neg _ (show 0 < (x : ℂ).re by simpa using hx),
      besselK_neg _ (show 0 < (ξ : ℂ).re by simpa using hξ), mul_neg π, Real.sinh_neg]
    push_cast; ring
  have h1 : ∫ y in (-Y)..Y, f y = 2 * ∫ y in (0 : ℝ)..Y, f y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (-Y) 0)
      (hfc.intervalIntegrable 0 Y)]
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := Y) f
    rw [neg_zero] at h2
    rw [← h2]
    simp only [heven]; ring
  have hR := integral_boundary_rect_eq_zero_of_differentiableOn (klG x ξ) (((-Y : ℝ) : ℂ) * I)
    (1 + (Y : ℂ) * I) (differentiable_klG hx hξ).differentiableOn
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im, one_re, one_im, mul_zero,
    sub_zero, mul_one, add_zero, zero_add, smul_eq_mul, ofReal_one, ofReal_zero] at hR
  have h3 : ∫ s in (0 : ℝ)..1, klG x ξ (s + ((-Y : ℝ) : ℂ) * I) =
      -∫ s in (0 : ℝ)..1, klG x ξ (s + Y * I) := by
    have h4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun s : ℝ => klG x ξ (s + ((-Y : ℝ) : ℂ) * I)) 1
    rw [sub_self, sub_zero] at h4
    rw [← h4, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← klG_one_sub]; congr 1; push_cast; ring
  rw [h3] at hR
  have h5 : ∫ y in (-Y)..Y, f y * ((ξ - x) / (x * ξ)) =
      1 / 2 * ((∫ y in (-Y)..Y, klG x ξ (1 + y * I)) - ∫ y in (-Y)..Y, klG x ξ (y * I)) := by
    have c1 : Continuous fun y : ℝ => klG x ξ (1 + y * I) := hG.comp (by fun_prop)
    have c2 : Continuous fun y : ℝ => klG x ξ (y * I) := hG.comp (by fun_prop)
    rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hf]
    rw [kl_christoffel _ hx hξ, mul_comm I (y : ℂ)]
  rw [intervalIntegral.integral_mul_const, h1] at h5
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_mul_I
  have h6 : (∫ y in (0 : ℝ)..Y, f y) * ((ξ - x) / (x * ξ)) =
      -(I / 2) * ∫ s in (0 : ℝ)..1, klG x ξ (s + Y * I) := by
    linear_combination (1 / 2 : ℂ) * h5 - (I / 4) * hR +
      ((1 / 4 : ℂ) * ((∫ y in (-Y)..Y, klG x ξ (1 + y * I)) - ∫ y in (-Y)..Y, klG x ξ (y * I))) * hI
  rw [klS, mul_assoc, h6]
  field_simp

/-- `‖klS Y x ξ‖ ≤ C x(1+ξ)^{3/2}/|ξ − x|`, uniformly in `Y`. -/
theorem exists_norm_klS_le {x : ℝ} (hx : 0 < x) : ∃ C : ℝ, 0 < C ∧ ∀ Y ξ : ℝ, 0 < ξ → ξ ≠ x →
    ‖klS Y x ξ‖ ≤ C * ((1 + ξ) * √(1 + ξ) / |ξ - x|) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_klK_le
  have hWx := klW_pos hx
  refine ⟨1 / π * (2 * (C * klW x) * C) * x, by positivity, fun Y ξ hξ hne => ?_⟩
  have hWξ := klW_pos hξ
  have hd : 0 < |ξ - x| := abs_pos.2 (sub_ne_zero.2 hne)
  have h := congrArg norm (klS_eq Y hx hξ)
  have hi : ‖∫ s in (0 : ℝ)..1, klG x ξ (s + Y * I)‖ ≤ 2 * (C * klW x) * (C * klW ξ) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    have r1 : ((s : ℂ) + Y * I).re = s := by simp
    have r2 : (1 - ((s : ℂ) + Y * I)).re = 1 - s := by simp
    have b1 := hC (s + Y * I) (by rw [r1]; exact hs.1.le) (by rw [r1]; exact hs.2)
    have b2 := hC (1 - (s + Y * I)) (by rw [r2]; linarith [hs.2]) (by rw [r2]; linarith [hs.1])
    rw [klG]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have m1 := mul_le_mul (b1 x hx) (b2 ξ hξ) (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul (b2 x hx) (b1 ξ hξ) (norm_nonneg _) (by positivity)
    linarith
  have e1 : ‖((ξ : ℂ) - x) / (x * ξ)‖ = |ξ - x| / (x * ξ) := by
    rw [norm_div, ← ofReal_sub, ← ofReal_mul, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
  have e2 : ‖-(I / (π : ℂ))‖ = 1 / π := by
    rw [norm_neg, norm_div, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, norm_mul, e1, e2] at h
  rw [sub_zero, abs_one, mul_one] at hi
  have h2 : ‖klS Y x ξ‖ * (|ξ - x| / (x * ξ)) ≤ 1 / π * (2 * (C * klW x) * (C * klW ξ)) := by
    rw [h]; gcongr
  calc ‖klS Y x ξ‖ = ‖klS Y x ξ‖ * (|ξ - x| / (x * ξ)) * (x * ξ / |ξ - x|) := by field_simp
    _ ≤ 1 / π * (2 * (C * klW x) * (C * klW ξ)) * (x * ξ / |ξ - x|) := by gcongr
    _ = _ := by rw [klW, klW]; field_simp

end Azurite.DLMF
