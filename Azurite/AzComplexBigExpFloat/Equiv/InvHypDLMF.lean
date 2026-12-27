/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.InverseHyp
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrigDLMF
public import Azurite.Texts.DLMF.Chapter4.Section37Log

@[expose] public section

/-!
# The inverse hyperbolic functions are those of the DLMF

The functions `carcsinh`, `carccosh` and `carctanh` in the specifications of `asinh`, `acosh` and `atanh` are the principal
values of DLMF §4.37(ii), which the DLMF defines by integrals (`arcsinhD`, `arccoshD`, `arctanhD`):

* `carcsinh_eq_arcsinhD`, `carccosh_eq_arccoshD`, `carctanh_eq_arctanhD`: off the branch cuts, and at the branch points `±i` and `1` for the
  first two;
* `tendsto_arcsinhD_right`, `tendsto_arccoshD_upper`, `tendsto_arctanhD_upper`: on the cuts they are the limits from the right side for
  `arcsinh` and from the upper side for the others (4.37.17–4.37.18, 4.37.22–4.37.23 and 4.37.25).
-/

namespace Azurite

open Complex Filter Topology Azurite.DLMF
open scoped Real

theorem invBeta_neg (x y : ℝ) : invBeta (-x) y = -invBeta x y := by
  unfold invBeta invAlpha invDelta invD; rw [neg_sq, neg_div]

theorem invDelta_neg (x y : ℝ) : invDelta (-x) y = invDelta x y := by unfold invDelta invD; rw [neg_sq]

/-- `arcsinh z = −i arcsin (iz)`, also on the cuts. -/
theorem carcsinh_eq (z : ℂ) : carcsinh z = -I * carcsin (I * z) := by
  apply Complex.ext
  · simp [carcsinh, swapC, carcsin, invDelta_neg]
  · simp [carcsinh, swapC, carcsin, invBeta_neg, Real.arcsin_neg]

/-- **`arcsinh`** off the cuts and at the branch points. -/
theorem carcsinh_eq_arcsinhD {z : ℂ} (h : z ∈ arcsinhCut ∨ z = I ∨ z = -I) : carcsinh z = arcsinhD z := by
  rw [carcsinh_eq, arcsinhD_eq, carcsin_eq_arcsinD]
  rcases h with h | rfl | rfl
  · exact Or.inl (I_mul_mem_arcsinCut.mpr h)
  · exact Or.inr (Or.inr I_mul_I)
  · exact Or.inr (Or.inl (by rw [mul_neg, I_mul_I, neg_neg]))

/-- **`arcsinh` on the cuts** is the limit from the right side. -/
theorem tendsto_arcsinhD_right {y : ℝ} (hy : 1 < |y|) :
    Tendsto arcsinhD (𝓝[{z | 0 < z.re}] (y * I)) (𝓝 (carcsinh (y * I))) := by
  have h := ((tendsto_arcsinD_upper (x := -y) (by rwa [abs_neg])).comp (tendsto_I_mul_re_side y).1).const_mul (-I)
  rw [carcsinh_eq, show I * ((y : ℂ) * I) = ((-y : ℝ) : ℂ) by push_cast; linear_combination (y : ℂ) * I_sq]
  exact h.congr fun z => (arcsinhD_eq z).symm

/-- Two numbers with the same hyperbolic cosine and positive real parts. -/
theorem eq_of_cosh_eq {v w : ℂ} (h : cosh v = cosh w) (hv : 0 < v.re) (hw : 0 < w.re) (hi : |w.im - v.im| < 2 * π) : v = w := by
  rw [← cos_mul_I, ← cos_mul_I, Complex.cos_eq_cos_iff] at h
  obtain ⟨k, h | h⟩ := h
  · have h1 := congrArg re h
    simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, add_re, ofReal_re, ofReal_im, intCast_re, intCast_im, re_ofNat,
      im_ofNat, mul_im, zero_mul, add_zero, sub_zero] at h1
    have hk : k = 0 := by
      have h2 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
        refine lt_of_eq_of_lt ?_ hi
        rw [← abs_neg]; congr 1; linarith
      have h3 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
      have h4 : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.mp h4
    rw [hk] at h
    have h5 : w * I = v * I := by rw [h]; push_cast; ring
    exact (mul_right_cancel₀ I_ne_zero h5).symm
  · have h1 := congrArg im h
    simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, sub_im, ofReal_re, ofReal_im, intCast_re, intCast_im, re_ofNat,
      im_ofNat, mul_im, zero_mul, add_zero, sub_zero] at h1
    linarith

theorem im_cosh (w : ℂ) : (cosh w).im = Real.sinh w.re * Real.sin w.im := by
  conv_lhs => rw [← re_add_im w, cosh_add, cosh_mul_I, sinh_mul_I]
  simp [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]

/-- The real part of a number whose hyperbolic cosine is on the same side of the real axis. -/
theorem re_pos_of_cosh {w : ℂ} (h : 0 < (cosh w).im ∧ 0 ≤ w.im ∧ w.im ≤ π ∨ (cosh w).im < 0 ∧ w.im ≤ 0 ∧ -π ≤ w.im) : 0 < w.re := by
  rw [im_cosh] at h
  by_contra hc
  have h1 : Real.sinh w.re ≤ 0 := Real.sinh_nonpos_iff.mpr (not_lt.mp hc)
  rcases h with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · exact absurd h2 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h1 (Real.sin_nonneg_of_nonneg_of_le_pi h3 h4)))
  · exact absurd h2 (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h1 (Real.sin_nonpos_of_nonpos_of_neg_pi_le h3 h4)))

/-- **`arccosh`** off the cut and at the branch point `1`. -/
theorem carccosh_eq_arccoshD {z : ℂ} (h : z ∈ arccoshCut ∨ z = 1) : carccosh z = arccoshD z := by
  have a0 := Real.arccos_nonneg (invBeta z.re z.im)
  have a1 := Real.arccos_le_pi (invBeta z.re z.im)
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have c1 : (carccosh z).im = -Real.arccos (invBeta z.re z.im) := by simp [carccosh, upSign, hi]
    have hD := cosh_arccoshD (z := z) (Or.inl hi.ne)
    have d1 := im_arccoshD_nonpos hi
    have d2 : -π ≤ (arccoshD z).im := by rw [arccoshD_eq_log (Or.inl hi.ne), log_im]; exact (neg_pi_lt_arg _).le
    refine eq_of_cosh_eq (by rw [cosh_carccosh, hD]) (re_pos_of_cosh (Or.inr ⟨by rwa [cosh_carccosh], ?_, ?_⟩))
      (re_pos_of_cosh (Or.inr ⟨by rwa [hD], d1, d2⟩)) ?_
    · rw [c1]; linarith
    · rw [c1]; linarith
    · rw [c1, abs_lt]; constructor <;> linarith [Real.pi_pos]
  · have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hx : 1 ≤ z.re := by
      rcases h with h | h
      · exact (h.resolve_left (not_not.mpr hi)).le
      · rw [h]; simp
    rw [hz, arccoshD_ofReal hx]
    rcases hx.eq_or_lt with h1 | h1
    · rw [← h1]
      apply Complex.ext <;> simp [carccosh, invDelta_zero_of_le, invBeta_zero_of_le, Real.arcosh]
    · have h2 : 1 < |z.re| := by rwa [abs_of_pos (by linarith)]
      apply Complex.ext
      · simp [carccosh, arsinh_invDelta_zero_of_lt h2, abs_of_pos (by linarith : 0 < z.re)]
      · simp [carccosh, invBeta_zero_of_lt h2, not_lt.mpr (by linarith : 0 ≤ z.re)]
  · have c1 : (carccosh z).im = Real.arccos (invBeta z.re z.im) := by simp [carccosh, upSign, not_lt.mpr hi.le]
    have hD := cosh_arccoshD (z := z) (Or.inl hi.ne')
    have d1 := im_arccoshD_nonneg hi
    have d2 : (arccoshD z).im ≤ π := by rw [arccoshD_eq_log (Or.inl hi.ne'), log_im]; exact arg_le_pi _
    refine eq_of_cosh_eq (by rw [cosh_carccosh, hD]) (re_pos_of_cosh (Or.inl ⟨by rwa [cosh_carccosh], ?_, ?_⟩))
      (re_pos_of_cosh (Or.inl ⟨by rwa [hD], d1, d2⟩)) ?_
    · rw [c1]; exact a0
    · rw [c1]; exact a1
    · rw [c1, abs_lt]; constructor <;> linarith [Real.pi_pos]

/-- **`arccosh` on the cut** is the limit from the upper side. -/
theorem tendsto_arccoshD_upper {x : ℝ} (hx : x < 1) : Tendsto arccoshD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carccosh x)) := by
  rcases lt_or_ge (-1) x with h | h
  · have h1 : |x| ≤ 1 := abs_le.mpr ⟨h.le, hx.le⟩
    have e : carccosh x = log (I * ((√(1 - x ^ 2) : ℝ) : ℂ) + x) := by
      have h2 : I * ((√(1 - x ^ 2) : ℝ) : ℂ) + x = exp ((Real.arccos x : ℂ) * I) := by
        rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arccos h.le hx.le, Real.sin_arccos]; ring
      rw [h2, log_exp (by simpa using by linarith [Real.arccos_nonneg x, Real.pi_pos]) (by simpa using Real.arccos_le_pi x)]
      apply Complex.ext <;> simp [carccosh, invDelta_zero_of_le h1, invBeta_zero_of_le h1, upSign]
    rw [e]
    exact (dlmf_4_37_22 ⟨h, hx.le⟩).1
  · have e : carccosh x = π * I + ((Real.log (√(x ^ 2 - 1) - x) : ℝ) : ℂ) := by
      rcases h.eq_or_lt with h1 | h1
      · rw [h1]
        apply Complex.ext <;> simp [carccosh, invDelta_zero_of_le, invBeta_zero_of_le, upSign]
      · have h2 : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
        apply Complex.ext
        · simp [carccosh, arsinh_invDelta_zero_of_lt h2, abs_of_neg (by linarith : x < 0), Real.arcosh, add_comm, sub_eq_add_neg]
        · simp [carccosh, invBeta_zero_of_lt h2, upSign, (by linarith : x < 0)]
    rw [e]
    exact (dlmf_4_37_23 h).1

/-- **`arctanh`** off the cuts. -/
theorem carctanh_eq_arctanhD {z : ℂ} (h : z ∈ arctanhCut) : carctanh z = arctanhD z := by
  have hs : swapC z ∈ arctanCut := h
  have hconj : arctanhD ((starRingEnd ℂ) z) = (starRingEnd ℂ) (arctanhD z) := by
    rw [arctanhD, arctanhD, ← intervalIntegral_conj]
    congr 1; funext s
    simp
  rw [carctanh, arctan_eq_arctanD hs, swapC_eq z, arctanD_I_mul_arctanhD, hconj, swapC_eq]
  simp only [map_mul, conj_I, Complex.conj_conj]
  linear_combination (-(arctanhD z)) * I_sq

/-- **`arctanh` on the cuts** is the limit from the upper side. -/
theorem tendsto_arctanhD_upper {x : ℝ} (hx : 1 < |x|) : Tendsto arctanhD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carctanh x)) := by
  have e : carctanh x = π / 2 * I + 1 / 2 * (Real.log ((x + 1) / (x - 1)) : ℂ) := by
    have h1 : swapC (x : ℂ) = (x : ℂ) * I := by apply Complex.ext <;> simp [swapC]
    rw [carctanh, h1, arctan_cut_value hx, swapC_eq]
    simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat]
    linear_combination (-(Real.log ((x + 1) / (x - 1)) : ℂ) / 2) * I_sq
  rw [e]
  exact (dlmf_4_37_25 hx).1

end Azurite
