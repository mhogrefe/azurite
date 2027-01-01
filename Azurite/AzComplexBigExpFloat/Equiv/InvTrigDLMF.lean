/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.InverseTrig
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig
public import Azurite.Texts.DLMF.Chapter4.Section23

@[expose] public section

/-!
# The inverse trigonometric functions are those of the DLMF

The functions `carcsin`, `carccos` and `Complex.arctan` in the specifications of `asin`, `acos` and `atan`
are the principal values of DLMF §4.23(ii), which the DLMF defines by integrals (`arcsinD`, `arccosD`, `arctanD`):

* `carcsin_eq_arcsinD`, `carccos_eq_arccosD`, `arctan_eq_arctanD`: off the branch cuts, and at `±1` for the first two;
* `tendsto_arcsinD_upper`, `tendsto_arccosD_upper`, `tendsto_arctanD_right`: on the cuts they are the limits from the upper side, and for
  `arctan` from the right side (4.23.20–4.23.21, 4.23.24–4.23.25 and 4.23.27).
-/

namespace Azurite

open Complex Filter Topology Azurite.DLMF
open scoped Real

theorem invBeta_sq_lt_one {x y : ℝ} (h : y ≠ 0 ∨ |x| < 1) : |invBeta x y| < 1 := by
  by_cases hy : y = 0
  · rw [hy, invBeta_zero_of_le (h.resolve_left (not_not.mpr hy)).le]
    exact h.resolve_left (not_not.mpr hy)
  · rw [← sq_lt_one_iff_abs_lt_one, invBeta_sq]
    have := (invGamma_ne_zero hy x).1
    have : 0 < invGamma x y ^ 2 := by positivity
    linarith

theorem carcsin_mem_sinStrip {z : ℂ} (h : z ∈ arcsinCut) : carcsin z ∈ sinStrip := by
  obtain ⟨h1, h2⟩ := abs_lt.mp (invBeta_sq_lt_one h)
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr h1, Real.arcsin_lt_pi_div_two.mpr h2⟩

/-- **`arcsin`** off the cuts and at the branch points. -/
theorem carcsin_eq_arcsinD {z : ℂ} (h : z ∈ arcsinCut ∨ z = 1 ∨ z = -1) : carcsin z = arcsinD z := by
  rcases h with h | rfl | rfl
  · have := arcsinD_sin (carcsin_mem_sinStrip h)
    rwa [sin_carcsin, eq_comm] at this
  · rw [arcsinD_one]
    apply Complex.ext
    · simp [carcsin, invBeta_zero_of_le]
    · simp [carcsin, invDelta_zero_of_le]
  · rw [arcsinD_neg_one]
    apply Complex.ext
    · simp [carcsin, invBeta_zero_of_le]
    · simp [carcsin, invDelta_zero_of_le]

/-- **`arccos`** off the cuts and at the branch points. -/
theorem carccos_eq_arccosD {z : ℂ} (h : z ∈ arcsinCut ∨ z = 1 ∨ z = -1) : carccos z = arccosD z := by
  rw [carccos_eq, dlmf_4_23_16, carcsin_eq_arcsinD h]
  push_cast
  rfl

/-- **`arctan`** off the cuts. -/
theorem arctan_eq_arctanD {z : ℂ} (h : z ∈ arctanCut) : Complex.arctan z = arctanD z := (arctanD_eq h).symm

theorem carcsin_cut {x : ℝ} : (1 < x → carcsin x = π / 2 + I * Real.log (√(x ^ 2 - 1) + x)) ∧
    (x < -1 → carcsin x = -(π / 2) + I * Real.log (√(x ^ 2 - 1) - x)) := by
  constructor <;> intro hx
  · have h : 1 < |x| := by rw [abs_of_pos (by linarith)]; exact hx
    apply Complex.ext
    · simp [carcsin, invBeta_zero_of_lt h, not_lt.mpr (by linarith : 0 ≤ x)]
    · simp [carcsin, arsinh_invDelta_zero_of_lt h, upSign, abs_of_pos (by linarith : 0 < x), Real.arcosh, add_comm]
  · have h : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
    apply Complex.ext
    · simp [carcsin, invBeta_zero_of_lt h, (by linarith : x < 0)]
    · simp [carcsin, arsinh_invDelta_zero_of_lt h, upSign, abs_of_neg (by linarith : x < 0), Real.arcosh, add_comm, sub_eq_add_neg]

/-- **`arcsin` on the cuts** is the limit from the upper side. -/
theorem tendsto_arcsinD_upper {x : ℝ} (hx : 1 < |x|) : Tendsto arcsinD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carcsin x)) := by
  obtain ⟨h1, h2, -⟩ := dlmf_4_23_20_21 (x := x)
  rcases lt_abs.mp hx with h | h
  · rw [carcsin_cut.1 h]; exact (h1 h).1
  · rw [carcsin_cut.2 (by linarith)]; exact (h2 (by linarith)).1

/-- **`arccos` on the cuts** is the limit from the upper side. -/
theorem tendsto_arccosD_upper {x : ℝ} (hx : 1 < |x|) : Tendsto arccosD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carccos x)) := by
  have h := (tendsto_arcsinD_upper hx).const_sub (((Real.pi / 2 : ℝ)) : ℂ)
  rw [← carccos_eq] at h
  refine h.congr fun z => ?_
  rw [dlmf_4_23_16]; push_cast; rfl

/-- **`arctan` on the cuts** is the limit from the right side. -/
theorem tendsto_arctanD_right {y : ℝ} (hy : 1 < |y|) :
    Tendsto arctanD (𝓝[{z | 0 < z.re}] (y * I)) (𝓝 (Complex.arctan (y * I))) := by
  rw [arctan_cut_value hy]
  exact (dlmf_4_23_27 hy).1

end Azurite
