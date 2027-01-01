/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.InverseRecip
public import Azurite.AzComplexBigExpFloat.Equiv.InvHypDLMF

@[expose] public section

/-!
# The inverses of the reciprocal functions are those of the DLMF

The functions `carccsc`, `carcsec`, `carccot`, `carccsch`, `carcsech` and `carccoth` in the specifications of `acsc`, `asec`, `acot`, `acsch`,
`asech` and `acoth` are the principal values `arccscD`, `arcsecD`, `arccotD` (DLMF 4.23.7–4.23.9), `arccschD`, `arcsechD` and `arccothD` (DLMF
4.37.7–4.37.9):

* `carccsc_eq_arccscD`, …, `carccoth_eq_arccothD`: off the branch cuts, and at the branch points except for `arccot` and `arccoth`;
* `tendsto_arccscD_upper`, …, `tendsto_arccothD_upper`: on the cuts they are the limits from the upper side of the real axis, and for
  `arccot` and `arccsch` from the right side of the imaginary axis.
-/

namespace Azurite

open Complex Filter Topology Azurite.DLMF
open scoped Real

/-! ### Conjugates -/

theorem invDelta_neg_im (x y : ℝ) : invDelta x (-y) = invDelta x y := by unfold invDelta invD; rw [neg_sq]

theorem invBeta_neg_im (x y : ℝ) : invBeta x (-y) = invBeta x y := by unfold invBeta invAlpha; rw [invDelta_neg_im]

theorem upSign_neg {y : ℝ} (hy : y ≠ 0) : upSign (-y) = -upSign y := by
  unfold upSign
  rcases lt_or_gt_of_ne hy with h | h
  · rw [ite_eq_right (by linarith), ite_eq_left h, neg_neg]
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]

/-- `arcsin (conj z) = conj (arcsin z)` off the cuts. -/
theorem carcsin_conj {z : ℂ} (h : z.im ≠ 0 ∨ |z.re| ≤ 1) : carcsin ((starRingEnd ℂ) z) = (starRingEnd ℂ) (carcsin z) := by
  apply Complex.ext
  · simp [carcsin, invBeta_neg_im]
  · by_cases hy : z.im = 0
    · simp [carcsin, hy, invDelta_zero_of_le (h.resolve_left (not_not.mpr hy))]
    · simp [carcsin, invDelta_neg_im, upSign_neg hy]

theorem carccos_conj {z : ℂ} (h : z.im ≠ 0 ∨ |z.re| ≤ 1) : carccos ((starRingEnd ℂ) z) = (starRingEnd ℂ) (carccos z) := by
  rw [carccos_eq, carccos_eq, carcsin_conj h, map_sub, conj_ofReal]

/-- `arcsinh (conj z) = conj (arcsinh z)` for all `z`. -/
theorem carcsinh_conj (z : ℂ) : carcsinh ((starRingEnd ℂ) z) = (starRingEnd ℂ) (carcsinh z) := by
  apply Complex.ext
  · simp [carcsinh, swapC, carcsin, invDelta_neg]
  · simp [carcsinh, swapC, carcsin, invBeta_neg, Real.arcsin_neg]

theorem carccosh_conj {z : ℂ} (h : z.im ≠ 0 ∨ 1 ≤ z.re) : carccosh ((starRingEnd ℂ) z) = (starRingEnd ℂ) (carccosh z) := by
  apply Complex.ext
  · simp [carccosh, invDelta_neg_im]
  · by_cases hy : z.im = 0
    · have hx := h.resolve_left (not_not.mpr hy)
      have h1 : invBeta z.re 0 = 1 := by
        rcases hx.eq_or_lt with h2 | h2
        · rw [← h2, invBeta_zero_of_le (by simp)]
        · rw [invBeta_zero_of_lt (by rwa [abs_of_pos (by linarith)]), ite_eq_right (by linarith)]
      simp [carccosh, hy, h1]
    · simp [carccosh, invBeta_neg_im, upSign_neg hy]

theorem atanRe_neg_im (x y : ℝ) : atanRe x (-y) = atanRe x y := by unfold atanRe; rw [neg_sq]

/-- `arctan (conj z) = conj (arctan z)` for `z ≠ ±i`, also on the cuts. -/
theorem arctan_conj {z : ℂ} (h : z.re ≠ 0 ∨ z.im ^ 2 ≠ 1) : Complex.arctan ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.arctan z) := by
  rw [arctan_parts h, arctan_parts (z := (starRingEnd ℂ) z) (by simpa using h)]
  apply Complex.ext
  · simp [atanRe_neg_im]
  · simp [atanIm_neg]

theorem carctanh_conj {z : ℂ} (h : z.im ≠ 0 ∨ |z.re| < 1) : carctanh ((starRingEnd ℂ) z) = (starRingEnd ℂ) (carctanh z) := by
  have hc : (starRingEnd ℂ) z ∈ arctanhCut := by
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  rw [carctanh_eq_arctanhD hc, carctanh_eq_arctanhD h, arctanhD, arctanhD, ← intervalIntegral_conj]
  congr 1; funext s
  simp

/-! ### Off the cuts -/

theorem recipC_conj_eq (z : ℂ) : recipC z = (starRingEnd ℂ) (1 / z) := by
  rw [one_div, ← conj_recipC, Complex.conj_conj]

theorem one_div_ofReal (x : ℝ) : (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) := by push_cast; rfl

/-- **`arccsc`** off the cut and at the branch points. -/
theorem carccsc_eq_arccscD {z : ℂ} (h : 1 / z ∈ arcsinCut ∨ 1 / z = 1 ∨ 1 / z = -1) : carccsc z = arccscD z := by
  rw [carccsc, recipC_conj_eq, carcsin_conj, Complex.conj_conj, carcsin_eq_arcsinD h]
  · rfl
  · rcases h with (h | h) | h | h
    exacts [Or.inl h, Or.inr h.le, Or.inr (by rw [h]; simp), Or.inr (by rw [h]; simp)]

/-- **`arcsec`** off the cut and at the branch points. -/
theorem carcsec_eq_arcsecD {z : ℂ} (h : 1 / z ∈ arcsinCut ∨ 1 / z = 1 ∨ 1 / z = -1) : carcsec z = arcsecD z := by
  rw [carcsec, recipC_conj_eq, carccos_conj, Complex.conj_conj, carccos_eq_arccosD h]
  · rfl
  · rcases h with (h | h) | h | h
    exacts [Or.inl h, Or.inr h.le, Or.inr (by rw [h]; simp), Or.inr (by rw [h]; simp)]

/-- **`arccot`** off the cut. -/
theorem carccot_eq_arccotD {z : ℂ} (h : 1 / z ∈ arctanCut) : carccot z = arccotD z := by
  rw [carccot, recipC_conj_eq, arctan_conj, Complex.conj_conj, arctan_eq_arctanD h]
  · rfl
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by have := (sq_lt_one_iff_abs_lt_one _).mpr h; exact this.ne)

/-- **`arccsch`** off the cut and at the branch points. -/
theorem carccsch_eq_arccschD {z : ℂ} (h : 1 / z ∈ arcsinhCut ∨ 1 / z = I ∨ 1 / z = -I) : carccsch z = arccschD z := by
  rw [carccsch, recipC_conj_eq, carcsinh_conj, Complex.conj_conj, carcsinh_eq_arcsinhD h]; rfl

/-- **`arcsech`** off the cuts and at the branch point `1`. -/
theorem carcsech_eq_arcsechD {z : ℂ} (h : 1 / z ∈ arccoshCut ∨ 1 / z = 1) : carcsech z = arcsechD z := by
  rw [carcsech, recipC_conj_eq, carccosh_conj, Complex.conj_conj, carccosh_eq_arccoshD h]
  · rfl
  · rcases h with (h | h) | h
    exacts [Or.inl h, Or.inr h.le, Or.inr (by rw [h]; simp)]

/-- **`arccoth`** off the cut. -/
theorem carccoth_eq_arccothD {z : ℂ} (h : 1 / z ∈ arctanhCut) : carccoth z = arccothD z := by
  rw [carccoth, recipC_conj_eq, carctanh_conj h, Complex.conj_conj, carctanh_eq_arctanhD h]; rfl

/-! ### On the cuts -/

/-- The limit from the lower side, for a function with `f (conj w) = conj (f w)`. -/
theorem tendsto_lower_of_upper {f : ℂ → ℂ} {x : ℝ} {L : ℂ} (hf : Tendsto f (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 L))
    (hc : ∀ w : ℂ, 0 < w.im → f ((starRingEnd ℂ) w) = (starRingEnd ℂ) (f w)) :
    Tendsto f (𝓝[{w | w.im < 0}] (x : ℂ)) (𝓝 ((starRingEnd ℂ) L)) := by
  have h1 : Tendsto (starRingEnd ℂ) (𝓝[{w | w.im < 0}] (x : ℂ)) (𝓝[{w | 0 < w.im}] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (continuous_conj.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := {w : ℂ | w.im < 0}))
      rwa [conj_ofReal] at this
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w.im < 0 := hw
      show 0 < ((starRingEnd ℂ) w).im
      rw [conj_im]; linarith
  refine (((continuous_conj.tendsto L).comp hf).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w.im < 0 := hw
  simp only [Function.comp_apply]
  rw [← hc _ (by rw [conj_im]; linarith), Complex.conj_conj]

theorem recipC_ofReal (x : ℝ) : recipC (x : ℂ) = ((1 / x : ℝ) : ℂ) := by rw [recipC_conj_eq, one_div_ofReal, conj_ofReal]

theorem one_lt_abs_one_div' {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) : 1 < |1 / x| := by
  rw [abs_div, abs_one]; exact one_lt_one_div (abs_pos.mpr hx0) hx

/-- **`arccsc` on the cut** is the limit from the upper side. -/
theorem tendsto_arccscD_upper {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    Tendsto arccscD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carccsc x)) := by
  have h := tendsto_lower_of_upper (tendsto_arcsinD_upper (one_lt_abs_one_div' hx0 hx)) (fun w hw => by
    rw [← carcsin_eq_arcsinD (Or.inl (Or.inl (by simpa using hw.ne'))), ← carcsin_eq_arcsinD (Or.inl (Or.inl hw.ne')),
      carcsin_conj (Or.inl hw.ne')])
  rw [carccsc, recipC_ofReal]
  exact h.comp (tendsto_one_div_nhdsWithin hx0).1

/-- **`arcsec` on the cut** is the limit from the upper side. -/
theorem tendsto_arcsecD_upper {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    Tendsto arcsecD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carcsec x)) := by
  have h := tendsto_lower_of_upper (tendsto_arccosD_upper (one_lt_abs_one_div' hx0 hx)) (fun w hw => by
    rw [← carccos_eq_arccosD (Or.inl (Or.inl (by simpa using hw.ne'))), ← carccos_eq_arccosD (Or.inl (Or.inl hw.ne')),
      carccos_conj (Or.inl hw.ne')])
  rw [carcsec, recipC_ofReal]
  exact h.comp (tendsto_one_div_nhdsWithin hx0).1

/-- **`arcsech` on the cuts** is the limit from the upper side. -/
theorem tendsto_arcsechD_upper {x : ℝ} (hx0 : x ≠ 0) (hx : x < 0 ∨ 1 < x) :
    Tendsto arcsechD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carcsech x)) := by
  have hx1 : 1 / x < 1 := by
    rcases hx with h | h
    · exact (one_div_neg.mpr h).trans one_pos
    · rw [div_lt_one (by linarith)]; exact h
  have h := tendsto_lower_of_upper (tendsto_arccoshD_upper hx1) (fun w hw => by
    rw [← carccosh_eq_arccoshD (Or.inl (Or.inl (by simpa using hw.ne'))), ← carccosh_eq_arccoshD (Or.inl (Or.inl hw.ne')),
      carccosh_conj (Or.inl hw.ne')])
  rw [carcsech, recipC_ofReal]
  exact h.comp (tendsto_one_div_nhdsWithin hx0).1

/-- **`arccoth` on the cut** is the limit from the upper side. -/
theorem tendsto_arccothD_upper {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    Tendsto arccothD (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (carccoth x)) := by
  have h := tendsto_lower_of_upper (tendsto_arctanhD_upper (one_lt_abs_one_div' hx0 hx)) (fun w hw => by
    rw [← carctanh_eq_arctanhD (Or.inl (by simpa using hw.ne')), ← carctanh_eq_arctanhD (Or.inl hw.ne'),
      carctanh_conj (Or.inl hw.ne')])
  rw [carccoth, recipC_ofReal]
  exact h.comp (tendsto_one_div_nhdsWithin hx0).1

theorem one_div_mul_I (y : ℝ) : 1 / ((y : ℂ) * I) = ((-1 / y : ℝ) : ℂ) * I := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · have hy : (y : ℂ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp
    rw [I_sq, neg_neg]

theorem one_lt_abs_neg_one_div {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < 1) : 1 < |-1 / y| := by
  rw [neg_div, abs_neg]; exact one_lt_abs_one_div' hy0 hy

/-- **`arccot` on the cut** is the limit from the right side. -/
theorem tendsto_arccotD_right {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < 1) :
    Tendsto arccotD (𝓝[{z | 0 < z.re}] (y * I)) (𝓝 (carccot (y * I))) := by
  have h1 := one_lt_abs_neg_one_div hy0 hy
  rw [carccot, recipC_conj_eq, one_div_mul_I, arctan_conj (Or.inr (by
    simpa using ((one_lt_sq_iff_one_lt_abs _).mpr h1).ne')), Complex.conj_conj]
  exact (tendsto_arctanD_right h1).comp (tendsto_one_div_re_side hy0).1

/-- **`arccsch` on the cut** is the limit from the right side. -/
theorem tendsto_arccschD_right {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < 1) :
    Tendsto arccschD (𝓝[{z | 0 < z.re}] (y * I)) (𝓝 (carccsch (y * I))) := by
  rw [carccsch, recipC_conj_eq, one_div_mul_I, carcsinh_conj, Complex.conj_conj]
  exact (tendsto_arcsinhD_right (one_lt_abs_neg_one_div hy0 hy)).comp (tendsto_one_div_re_side hy0).1

end Azurite
