/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14Inversion
public import Azurite.Texts.DLMF.Chapter9.Section8Phase
public import Azurite.Texts.DLMF.Chapter9.Section11Laplace
public import Azurite.Texts.DLMF.Chapter9.Section11Square
public import Azurite.Texts.DLMF.Chapter10.Section21UnifAiry

@[expose] public section

/-!
# DLMF §1.17(ii): the Dirac delta by Airy functions

**1.17.16** (`dlmf_1_17_16`), `δ(x − a) = ∫_{−∞}^∞ Ai(t − x)Ai(t − a)dt`, read as the other formulas of §1.17(ii): with a test function `φ`
and the integrals interchanged, as `lim_{S → ∞}∫_{−S}^∞ Ai(t − a)(∫Ai(t − x)φ(x)dx)dt = φ(a)`, for `φ` integrable on `ℝ`, of bounded
variation near `a` and continuous at `a`. The integral converges absolutely at `∞`.

Method. The truncated kernel `∫_{−S}^∞ Ai(t − x)Ai(t − a)dt` is `airyCD S x a/(x − a)`,
`airyCD S x a = Ai′(−S − x)Ai(−S − a) − Ai(−S − x)Ai′(−S − a)` (`integral_airy_kernel`). By 9.7.9 and 9.7.10 it is close to the kernel
`sin(√S(x − a))/(π(x − a))` of Fourier's inversion formula: the difference tends to `0` for `x ≠ a` (`tendsto_airyCD`) and is bounded,
uniformly in `x` and in large `S`: near `a` by the derivative of `airyCD` (`airyCD_near`), elsewhere by `Ai(u) = O(|u|^{−1/4})`,
`Ai′(u) = O(|u|^{1/4})` (`airyCD_far`). So 1.17.16 follows from 1.14.3 by dominated convergence.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The truncated kernel -/

/-- `Ai′(−S − x)Ai(−S − a) − Ai(−S − x)Ai′(−S − a)`. -/
noncomputable def airyCD (S x a : ℝ) : ℝ := Airy.AiD (-S - x) * Airy.Ai (-S - a) - Airy.Ai (-S - x) * Airy.AiD (-S - a)

theorem integrableOn_airy_shift (S a : ℝ) : IntegrableOn (fun t => Airy.Ai (t - a)) (Ioi (-S)) := by
  obtain ⟨M, hM, h⟩ := expDecay_airyAi.bound (S + a)
  have h1 : IntegrableOn (fun t : ℝ => M * Real.exp (a / 2) * Real.exp (-(1 / 2) * t)) (Ioi (-S)) :=
    (exp_neg_integrableOn_Ioi (-S) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine Integrable.mono' h1 (continuous_airyAi_real.comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine (h (t - a) (by linarith [mem_Ioi.1 ht])).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem integrableOn_airy_mul (S x a : ℝ) : IntegrableOn (fun t => Airy.Ai (t - x) * Airy.Ai (t - a)) (Ioi (-S)) := by
  obtain ⟨M, hM, h⟩ := expDecay_airyAi.bound (S + x)
  refine Integrable.mono' ((integrableOn_airy_shift S a).norm.const_mul (M * Real.exp ((S + x) / 2)))
    ((continuous_airyAi_real.comp (by fun_prop)).mul (continuous_airyAi_real.comp (by fun_prop))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.1 ht
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((h (t - x) (by linarith)).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM

/-- `(x − a)∫_{−S}^∞ Ai(t − x)Ai(t − a)dt = Ai′(−S − x)Ai(−S − a) − Ai(−S − x)Ai′(−S − a)`. -/
theorem integral_airy_kernel (S x a : ℝ) :
    (x - a) * ∫ t in Ioi (-S), Airy.Ai (t - x) * Airy.Ai (t - a) = airyCD S x a := by
  have hs : ∀ (c t : ℝ), HasDerivAt (fun t : ℝ => t - c) 1 t := fun c t => (hasDerivAt_id t).sub_const c
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Airy.Ai (t - x) * Airy.AiD (t - a) - Airy.AiD (t - x) * Airy.Ai (t - a))
      ((x - a) * (Airy.Ai (t - x) * Airy.Ai (t - a))) t := fun t => by
    have a1 := (Airy.hasDerivAt_Ai (t - x)).comp t (hs x t)
    have a2 := (Airy.hasDerivAt_AiD (t - a)).comp t (hs a t)
    have a3 := (Airy.hasDerivAt_AiD (t - x)).comp t (hs x t)
    have a4 := (Airy.hasDerivAt_Ai (t - a)).comp t (hs a t)
    refine ((a1.fun_mul a2).fun_sub (a3.fun_mul a4)).congr_deriv ?_
    simp only [Function.comp]; ring
  have t1 : ∀ c : ℝ, Tendsto (fun t : ℝ => t - c) atTop atTop := fun c => tendsto_atTop_add_const_right _ _ tendsto_id
  have hlim : Tendsto (fun t => Airy.Ai (t - x) * Airy.AiD (t - a) - Airy.AiD (t - x) * Airy.Ai (t - a)) atTop (𝓝 0) := by
    have := ((tendsto_airyAi_atTop.comp (t1 x)).mul (tendsto_airyAiD_atTop.comp (t1 a))).sub
      ((tendsto_airyAiD_atTop.comp (t1 x)).mul (tendsto_airyAi_atTop.comp (t1 a)))
    simpa using this
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) ((integrableOn_airy_mul S x a).const_mul (x - a)) hlim
  rw [integral_const_mul] at h
  rw [h, airyCD]; ring

/-! ### Bounds of `Ai` and `Ai′` -/

/-- `Ai(u)² ≤ C/(1 + |u|)^{1/2}`, `Ai′(u)² ≤ C(1 + |u|)^{1/2}`. -/
theorem exists_airy_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, Airy.Ai u ^ 2 * √(1 + |u|) ≤ C ∧ Airy.AiD u ^ 2 ≤ C * √(1 + |u|) := by
  obtain ⟨C₁, h1⟩ := airyM_sq_scale_upper
  obtain ⟨C₂, h2⟩ := airyN_sq_scale_upper
  obtain ⟨M₁, hM1, h3⟩ := expDecay_airyAi.bound 0
  obtain ⟨M₂, hM2, h4⟩ := expDecay_airyAiD.bound 0
  have hC : 0 ≤ |C₁| + |C₂| + M₁ ^ 2 + M₂ ^ 2 := by positivity
  refine ⟨|C₁| + |C₂| + M₁ ^ 2 + M₂ ^ 2, hC, fun u => ?_⟩
  have hs0 : 0 ≤ √(1 + |u|) := Real.sqrt_nonneg _
  have hs1 : 1 ≤ √(1 + |u|) := Real.one_le_sqrt.2 (by linarith [abs_nonneg u])
  have p1 := sq_nonneg M₁
  have p2 := sq_nonneg M₂
  have p3 := abs_nonneg C₁
  have p4 := abs_nonneg C₂
  rcases le_total u 0 with hu | hu
  · have e : 1 + |u| = 1 - u := by rw [abs_of_nonpos hu]; ring
    have b1 := h1 u hu
    have b2 := h2 u hu
    rw [e] at hs0 hs1 ⊢
    have c1 : Airy.Ai u ^ 2 ≤ airyM u ^ 2 := by rw [airyM_sq]; linarith [sq_nonneg (Airy.Bi u)]
    have c2 : Airy.AiD u ^ 2 ≤ airyN u ^ 2 := by rw [airyN_sq]; linarith [sq_nonneg (Airy.BiD u)]
    refine ⟨(mul_le_mul_of_nonneg_right c1 hs0).trans (b1.trans (by linarith [le_abs_self C₁])), c2.trans (b2.trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂]) hs0
  · have e : 1 + |u| = 1 + u := by rw [abs_of_nonneg hu]
    have hE : Real.exp (-u / 2) ^ 2 = Real.exp (-u) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have b1 : Airy.Ai u ^ 2 ≤ M₁ ^ 2 * Real.exp (-u) := by
      rw [← hE, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h3 u (by simpa using hu)) 2
    have b2 : Airy.AiD u ^ 2 ≤ M₂ ^ 2 * Real.exp (-u) := by
      rw [← hE, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h4 u (by simpa using hu)) 2
    have b3 : √(1 + u) ≤ Real.exp u := (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : √(1 + u) ≤ 1 + u).trans
      (by linarith [Real.add_one_le_exp u])
    have b4 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have b5 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [e] at hs0 hs1 ⊢
    constructor
    · calc Airy.Ai u ^ 2 * √(1 + u) ≤ M₁ ^ 2 * Real.exp (-u) * Real.exp u := mul_le_mul b1 b3 hs0 (by positivity)
        _ = M₁ ^ 2 := by rw [mul_assoc, b4, mul_one]
        _ ≤ _ := by linarith
    · calc Airy.AiD u ^ 2 ≤ M₂ ^ 2 * 1 := b2.trans (mul_le_mul_of_nonneg_left b5 p2)
        _ ≤ _ := mul_le_mul (by linarith) hs1 zero_le_one hC

/-- `|Ai(u)Ai′(v)| ≤ 2C|u − v|` for `|u − v| ≥ 1`. -/
theorem abs_airy_mul_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ u : ℝ, Airy.Ai u ^ 2 * √(1 + |u|) ≤ C ∧ Airy.AiD u ^ 2 ≤ C * √(1 + |u|)) {u v : ℝ}
    (huv : 1 ≤ |u - v|) : |Airy.Ai u * Airy.AiD v| ≤ 2 * C * |u - v| := by
  set d := |u - v| with hd
  have hu0 := abs_nonneg u
  have hsu : 0 < √(1 + |u|) := Real.sqrt_pos.2 (by linarith)
  have h1 : 1 + |v| ≤ (1 + |u|) * (2 * d) ^ 2 := by
    have : |v| ≤ |u| + d := by
      have := abs_sub_abs_le_abs_sub v u; rw [abs_sub_comm v u] at this; linarith
    have hd2 : d ≤ d ^ 2 := by nlinarith
    have hd3 : |u| * 1 ≤ |u| * d ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hu0
    have e : (1 + |u|) * (2 * d) ^ 2 = 4 * d ^ 2 + 4 * (|u| * d ^ 2) := by ring
    rw [e]; linarith
  have h2 : √(1 + |v|) ≤ √(1 + |u|) * (2 * d) := by
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
  have h3 : (Airy.Ai u * Airy.AiD v) ^ 2 ≤ (2 * C * d) ^ 2 := by
    rw [mul_pow]
    calc Airy.Ai u ^ 2 * Airy.AiD v ^ 2 ≤ Airy.Ai u ^ 2 * (C * (√(1 + |u|) * (2 * d))) :=
          mul_le_mul_of_nonneg_left ((h v).2.trans (mul_le_mul_of_nonneg_left h2 hC)) (sq_nonneg _)
      _ = (Airy.Ai u ^ 2 * √(1 + |u|)) * (C * (2 * d)) := by ring
      _ ≤ C * (C * (2 * d)) := mul_le_mul_of_nonneg_right (h u).1 (by positivity)
      _ ≤ (2 * C * d) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg C) (by linarith : (0 : ℝ) ≤ d), sq_nonneg C]
  exact abs_le_of_sq_le_sq h3 (by positivity)

theorem airyCD_far : ∃ C : ℝ, 0 ≤ C ∧ ∀ S x a : ℝ, 1 ≤ |x - a| → |airyCD S x a| ≤ C * |x - a| := by
  obtain ⟨C, hC, h⟩ := exists_airy_sq_le
  refine ⟨4 * C, by positivity, fun S x a hxa => ?_⟩
  have e1 : |(-S - a) - (-S - x)| = |x - a| := by congr 1; ring
  have e2 : |(-S - x) - (-S - a)| = |x - a| := by rw [abs_sub_comm x a]; congr 1; ring
  have b1 := abs_airy_mul_le hC h (u := -S - a) (v := -S - x) (by rwa [e1])
  have b2 := abs_airy_mul_le hC h (u := -S - x) (v := -S - a) (by rwa [e2])
  rw [e1] at b1
  rw [e2] at b2
  rw [airyCD, mul_comm (Airy.AiD _)]
  exact (abs_sub _ _).trans (by linarith)

/-! ### The asymptotic form -/

/-- `√π s^{1/4}Ai(−s)`. -/
noncomputable def airyPs (s : ℝ) : ℝ := √π * s ^ (1 / 4 : ℝ) * Airy.Ai (-s)

/-- `√π s^{−1/4}Ai′(−s)`. -/
noncomputable def airyQs (s : ℝ) : ℝ := √π / s ^ (1 / 4 : ℝ) * Airy.AiD (-s)

theorem exists_airy_PQ_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 1 ≤ s →
    |airyPs s - Real.cos (airyXi s - π / 4)| ≤ K / s ∧ |airyQs s - Real.sin (airyXi s - π / 4)| ≤ K / s := by
  set c₁ : ℝ := |airyU 1| with hc1
  set c₂ : ℝ := |airyU 2 / ((1 / 2) ^ 6 * √(1 / 2))| with hc2
  set c₃ : ℝ := |airyV 1| with hc3
  set c₄ : ℝ := |(airyU 2 + 7 / 6 * airyU 1) / ((1 / 2) ^ 6 * √(1 / 2))| with hc4
  refine ⟨3 / 2 * (c₁ + c₃) + 9 / 4 * (c₂ + c₄), by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have hx : 2 / 3 * s ≤ airyXi s := by
    rw [airyXi]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hx0 : 0 < airyXi s := by linarith
  have i1 : 1 / airyXi s ≤ 3 / 2 * (1 / s) := by
    rw [show 3 / 2 * (1 / s) = 1 / (2 / 3 * s) by field_simp]; exact one_div_le_one_div_of_le (by positivity) hx
  have i2 : 1 / airyXi s ^ 2 ≤ 9 / 4 * (1 / s) := by
    have : 4 / 9 * s ≤ airyXi s ^ 2 := by nlinarith
    rw [show 9 / 4 * (1 / s) = 1 / (4 / 9 * s) by field_simp]; exact one_div_le_one_div_of_le (by positivity) this
  have h1s : 0 < 1 / s := by positivity
  have gen : ∀ {X m w u v : ℝ}, |w| ≤ 1 → |X - (m + w * (u / airyXi s))| ≤ v / (airyXi s ^ 2 * (1 / 2) ^ 6 * √(1 / 2)) →
      |X - m| ≤ 3 / 2 * (|u| * (1 / s)) + 9 / 4 * (|v / ((1 / 2) ^ 6 * √(1 / 2))| * (1 / s)) := fun {X m w u v} hw h => by
    have a1 : |w * (u / airyXi s)| ≤ |u| * (1 / airyXi s) := by
      rw [abs_mul, abs_div, abs_of_pos hx0, div_eq_mul_one_div |u|]
      exact mul_le_of_le_one_left (by positivity) hw
    have a2 : v / (airyXi s ^ 2 * (1 / 2) ^ 6 * √(1 / 2)) ≤ |v / ((1 / 2) ^ 6 * √(1 / 2))| * (1 / airyXi s ^ 2) := by
      rw [show v / (airyXi s ^ 2 * (1 / 2) ^ 6 * √(1 / 2)) = v / ((1 / 2) ^ 6 * √(1 / 2)) * (1 / airyXi s ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have a3 := abs_add_le (X - (m + w * (u / airyXi s))) (w * (u / airyXi s))
    rw [show X - (m + w * (u / airyXi s)) + w * (u / airyXi s) = X - m by ring] at a3
    have a4 := mul_le_mul_of_nonneg_left i1 (abs_nonneg u)
    have a5 := mul_le_mul_of_nonneg_left i2 (abs_nonneg (v / ((1 / 2) ^ 6 * √(1 / 2))))
    linarith
  have g1 : |airyPs s - Real.cos (airyXi s - π / 4)| ≤ 3 / 2 * (c₁ * (1 / s)) + 9 / 4 * (c₂ * (1 / s)) := gen (Real.abs_sin_le_one _) (airyAi_neg_real_approx hs0)
  have g2 : |airyQs s - Real.sin (airyXi s - π / 4)| ≤ 3 / 2 * (c₃ * (1 / s)) + 9 / 4 * (c₄ * (1 / s)) := gen (w := -Real.cos (airyXi s - π / 4)) (u := airyV 1) (X := airyQs s) (m := Real.sin (airyXi s - π / 4))
    (v := airyU 2 + 7 / 6 * airyU 1) (by rw [abs_neg]; exact Real.abs_cos_le_one _)
    (by rw [neg_mul, ← sub_eq_add_neg]; exact airyAiD_neg_real_approx hs0)
  have q1 : 0 ≤ c₁ * (1 / s) := by positivity
  have q2 : 0 ≤ c₂ * (1 / s) := by positivity
  have q3 : 0 ≤ c₃ * (1 / s) := by positivity
  have q4 : 0 ≤ c₄ * (1 / s) := by positivity
  have e : (3 / 2 * (c₁ + c₃) + 9 / 4 * (c₂ + c₄)) / s =
      3 / 2 * (c₁ * (1 / s)) + 3 / 2 * (c₃ * (1 / s)) + 9 / 4 * (c₂ * (1 / s)) + 9 / 4 * (c₄ * (1 / s)) := by ring
  rw [e]
  exact ⟨g1.trans (by linarith), g2.trans (by linarith)⟩

/-- `ξ(S + x) − ξ(S + a) = √S(x − a) + O(S^{−1/2})`. -/
theorem abs_airyXi_sub_le {S M x a : ℝ} (hM : 0 ≤ M) (hS : M < S) (hx : |x| ≤ M) (ha : |a| ≤ M) :
    |airyXi (S + x) - airyXi (S + a) - √S * (x - a)| ≤ M / √S * |x - a| := by
  have hS0 : 0 < S := hM.trans_lt hS
  have hsS : 0 < √S := Real.sqrt_pos.2 hS0
  have hmem : ∀ {y : ℝ}, |y| ≤ M → S + y ∈ Icc (S - M) (S + M) := fun {y} hy => by
    obtain ⟨h1, h2⟩ := abs_le.1 hy; exact ⟨by linarith, by linarith⟩
  have hd : ∀ u ∈ Icc (S - M) (S + M), HasDerivWithinAt (fun u => airyXi u - √S * u) (√u - √S) (Icc (S - M) (S + M)) u := fun u hu => by
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 : HasDerivAt airyXi (√u) u := by
      refine ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hu0.ne')).const_mul (2 / 3)).congr_deriv ?_
      rw [Real.sqrt_eq_rpow]; norm_num; ring
    exact (h1.sub (((hasDerivAt_id u).const_mul (√S)).congr_deriv (mul_one _))).hasDerivWithinAt
  have hb : ∀ u ∈ Icc (S - M) (S + M), ‖√u - √S‖ ≤ M / √S := fun u hu => by
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have h1 : (√u - √S) * (√u + √S) = u - S := by
      linear_combination Real.sq_sqrt hu0 - Real.sq_sqrt hS0.le
    have h2 : |√u - √S| * (√u + √S) ≤ M := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ √u + √S), ← abs_mul, h1]
      exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Real.norm_eq_abs, le_div_iff₀ hsS]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg u]) (abs_nonneg _)).trans h2
  have h := (convex_Icc (S - M) (S + M)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (hmem ha) (hmem hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [show airyXi (S + x) - airyXi (S + a) - √S * (x - a) =
    airyXi (S + x) - √S * (S + x) - (airyXi (S + a) - √S * (S + a)) by ring, show |x - a| = |S + x - (S + a)| by congr 1; ring]
  exact h

theorem airy_neg_eq_PQ {s : ℝ} (hs : 0 < s) :
    Airy.Ai (-s) = (√π)⁻¹ * (s ^ (1 / 4 : ℝ))⁻¹ * airyPs s ∧ Airy.AiD (-s) = (√π)⁻¹ * s ^ (1 / 4 : ℝ) * airyQs s := by
  have h1 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 : s ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  rw [airyPs, airyQs]
  constructor <;> field_simp

/-- `cos(θ − θ_b)` through `P` and `Q`, with errors `κ`. -/
theorem abs_PQ_sub_le {P Pb Q Qb θ θb B κ : ℝ} (hB : 1 ≤ B) (hPb : |Pb| ≤ B) (hQb : |Qb| ≤ B)
    (h1 : |P - Real.cos θ| ≤ κ) (h2 : |Pb - Real.cos θb| ≤ κ) (h3 : |Q - Real.sin θ| ≤ κ) (h4 : |Qb - Real.sin θb| ≤ κ) :
    |Q * Qb + P * Pb - Real.cos (θ - θb)| ≤ 4 * B * κ ∧ |Q * Pb - P * Qb - Real.sin (θ - θb)| ≤ 4 * B * κ := by
  have hκ : 0 ≤ κ := (abs_nonneg _).trans h1
  have m : ∀ {u v U : ℝ}, |u| ≤ κ → |v| ≤ U → U ≤ B → |u * v| ≤ B * κ := fun {u v U} hu hv hU => by
    rw [abs_mul, mul_comm B]; exact mul_le_mul hu (hv.trans hU) (abs_nonneg _) hκ
  have tri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
    (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
  constructor
  · rw [show Q * Qb + P * Pb - Real.cos (θ - θb) = (Q - Real.sin θ) * Qb + (Qb - Real.sin θb) * Real.sin θ + (P - Real.cos θ) * Pb +
      (Pb - Real.cos θb) * Real.cos θ by rw [Real.cos_sub]; ring]
    refine (tri _ _ _ _).trans ?_
    linarith [m h3 hQb le_rfl, m h4 (Real.abs_sin_le_one θ) hB, m h1 hPb le_rfl, m h2 (Real.abs_cos_le_one θ) hB]
  · rw [show Q * Pb - P * Qb - Real.sin (θ - θb) = (Q - Real.sin θ) * Pb + (Pb - Real.cos θb) * Real.sin θ + (P - Real.cos θ) * -Qb +
      (Qb - Real.sin θb) * -Real.cos θ by rw [Real.sin_sub]; ring]
    refine (tri _ _ _ _).trans ?_
    linarith [m h3 hPb le_rfl, m h2 (Real.abs_sin_le_one θ) hB, m h1 (by rwa [abs_neg] : |-Qb| ≤ B) le_rfl,
      m h4 (by rw [abs_neg]; exact Real.abs_cos_le_one θ : |-Real.cos θ| ≤ 1) hB]

/-- The size of `P`, `Q` and of the errors, for `s = S + x`, `|x| ≤ M`, `S ≥ 2M + 2`. -/
theorem airy_PQ_facts {K : ℝ} (hK : 0 ≤ K) (h : ∀ s : ℝ, 1 ≤ s →
    |airyPs s - Real.cos (airyXi s - π / 4)| ≤ K / s ∧ |airyQs s - Real.sin (airyXi s - π / 4)| ≤ K / s) {S M x : ℝ} (hM : 0 ≤ M)
    (hS : 2 * M + 2 ≤ S) (hx : |x| ≤ M) : 1 ≤ S + x ∧ |airyPs (S + x)| ≤ 1 + K ∧ |airyQs (S + x)| ≤ 1 + K ∧
      |airyPs (S + x) - Real.cos (airyXi (S + x) - π / 4)| ≤ 2 * K / S ∧
      |airyQs (S + x) - Real.sin (airyXi (S + x) - π / 4)| ≤ 2 * K / S := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hs1 : 1 ≤ S + x := by linarith
  have hS0 : 0 < S := by linarith
  obtain ⟨a1, a2⟩ := h (S + x) hs1
  have b1 : K / (S + x) ≤ K := div_le_self hK hs1
  have b2 : K / (S + x) ≤ 2 * K / S := by
    rw [div_le_div_iff₀ (by linarith) hS0]; nlinarith
  have c1 := abs_sub_abs_le_abs_sub (airyPs (S + x)) (Real.cos (airyXi (S + x) - π / 4))
  have c2 := abs_sub_abs_le_abs_sub (airyQs (S + x)) (Real.sin (airyXi (S + x) - π / 4))
  exact ⟨hs1, by linarith [Real.abs_cos_le_one (airyXi (S + x) - π / 4)], by linarith [Real.abs_sin_le_one (airyXi (S + x) - π / 4)],
    a1.trans b2, a2.trans b2⟩

/-- The amplitudes: with `g = (S + x)^{1/4}(S + a)^{1/4}`, both `g` and `(S + x)/g` are `√S + O(1)`. -/
theorem airy_amplitude {S M x a : ℝ} (hM : 0 ≤ M) (hS : 4 * (M + 1) ^ 2 ≤ S) (hx : |x| ≤ M) (ha : |a| ≤ M) :
    0 < (S + x) ^ (1 / 4 : ℝ) * (S + a) ^ (1 / 4 : ℝ) ∧ |(S + x) ^ (1 / 4 : ℝ) * (S + a) ^ (1 / 4 : ℝ) - √S| ≤ 1 ∧
      |(S + x) / ((S + x) ^ (1 / 4 : ℝ) * (S + a) ^ (1 / 4 : ℝ)) - √S| ≤ 1 := by
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have hSM : M < S := by nlinarith
  have hS0 : 0 < S := by linarith
  set r := √S with hr
  have hr2 : r ^ 2 = S := Real.sq_sqrt hS0.le
  have hrM : 2 * (M + 1) ≤ r := Real.le_sqrt_of_sq_le (by linarith [mul_pow 2 (M + 1) 2])
  have hr0 : 0 < r := by linarith
  have q4 : ∀ {u : ℝ}, 0 < u → (u ^ (1 / 4 : ℝ)) ^ 4 = u := fun {u} hu => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hs0 : 0 < S + x := by linarith
  have hb0 : 0 < S + a := by linarith
  have p1 := Real.rpow_pos_of_pos hs0 (1 / 4)
  have p2 := Real.rpow_pos_of_pos hb0 (1 / 4)
  set g := (S + x) ^ (1 / 4 : ℝ) * (S + a) ^ (1 / 4 : ℝ) with hg
  have hg0 : 0 < g := mul_pos p1 p2
  have hg4 : g ^ 4 = (S + x) * (S + a) := by rw [hg, mul_pow, q4 hs0, q4 hb0]
  -- `S − M ≤ g² ≤ S + M`
  have u1 : g ^ 2 ≤ S + M := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    calc (g ^ 2) ^ 2 = (S + x) * (S + a) := by rw [← hg4]; ring
      _ ≤ (S + M) * (S + M) := mul_le_mul (by linarith) (by linarith) hb0.le (by linarith)
      _ = _ := by ring
  have u2 : S - M ≤ g ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (sq_nonneg g) |>.2
    calc (S - M) ^ 2 = (S - M) * (S - M) := by ring
      _ ≤ (S + x) * (S + a) := mul_le_mul (by linarith) (by linarith) (by linarith) hs0.le
      _ = _ := by rw [← hg4]; ring
  -- `r − ½ ≤ g ≤ r + ½`
  have g1 : g ≤ r + 1 / 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have g2 : r - 1 / 2 ≤ g := by
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨hg0, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hg0]
    have : (r - 1) * g ≤ (r - 1) * (r + 1 / 2) := mul_le_mul_of_nonneg_left g1 (by linarith)
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hg0]
    have : (1 + r) * (r - 1 / 2) ≤ (1 + r) * g := mul_le_mul_of_nonneg_left g2 (by linarith)
    nlinarith

/-! ### Comparison with the kernel of Fourier's inversion formula -/

/-- Near `a`: `|airyCD S x a − (1/π)sin(√S(x − a))| ≤ C|x − a|`, uniformly for large `S`. -/
theorem airyCD_near (a : ℝ) : ∃ C S₀ : ℝ, 0 ≤ C ∧ ∀ S ≥ S₀, ∀ x : ℝ, |x - a| ≤ 1 →
    |airyCD S x a - 1 / π * Real.sin (√S * (x - a))| ≤ C * |x - a| := by
  obtain ⟨K, hK, h⟩ := exists_airy_PQ_le
  have hπ := Real.pi_gt_three
  have ha0 := abs_nonneg a
  set M := |a| + 1 with hM
  set B := 1 + K with hB
  have hM0 : 0 ≤ M := by linarith
  have hB1 : 1 ≤ B := by linarith
  refine ⟨2 * B ^ 2 + 8 * B * K + M, 4 * (M + 1) ^ 2, by positivity, fun S hS x hx => ?_⟩
  have hSge : 2 * M + 2 ≤ S := by nlinarith
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  set r := √S with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hS0
  have hrS : r ≤ S := Real.sqrt_le_iff.2 ⟨hS0.le, by nlinarith⟩
  have haM : |a| ≤ M := by linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := airy_PQ_facts hK h hM0 hSge haM
  have hd : ∀ y ∈ Icc (a - 1) (a + 1), HasDerivWithinAt (fun y => airyCD S y a - 1 / π * Real.sin (r * (y - a)))
      ((S + y) * Airy.Ai (-S - y) * Airy.Ai (-S - a) + Airy.AiD (-S - y) * Airy.AiD (-S - a) - 1 / π * (r * Real.cos (r * (y - a))))
      (Icc (a - 1) (a + 1)) y := fun y _ => by
    have hu : HasDerivAt (fun y : ℝ => -S - y) (-1) y := (hasDerivAt_id y).const_sub (-S)
    have h1 := ((Airy.hasDerivAt_AiD (-S - y)).comp y hu).mul_const (Airy.Ai (-S - a))
    have h2 := ((Airy.hasDerivAt_Ai (-S - y)).comp y hu).mul_const (Airy.AiD (-S - a))
    have h3 : HasDerivAt (fun y : ℝ => r * (y - a)) r y := by simpa using ((hasDerivAt_id y).sub_const a).const_mul r
    have h4 := (h3.sin).const_mul (1 / π)
    refine (((h1.fun_sub h2).fun_sub h4).congr_deriv ?_).hasDerivWithinAt
    ring
  have hb : ∀ y ∈ Icc (a - 1) (a + 1),
      ‖(S + y) * Airy.Ai (-S - y) * Airy.Ai (-S - a) + Airy.AiD (-S - y) * Airy.AiD (-S - a) - 1 / π * (r * Real.cos (r * (y - a)))‖ ≤
        2 * B ^ 2 + 8 * B * K + M := fun y hy => by
    have hya : |y - a| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyM : |y| ≤ M := by
      have := abs_add_le (y - a) a; rw [sub_add_cancel] at this; linarith
    obtain ⟨c1, c2, c3, c4, c5⟩ := airy_PQ_facts hK h hM0 hSge hyM
    obtain ⟨g0, g1, g2⟩ := airy_amplitude hM0 hS hyM haM
    have hs0 : 0 < S + y := by linarith
    have hb0 : 0 < S + a := by linarith
    have e1 := airy_neg_eq_PQ hs0
    have e2 := airy_neg_eq_PQ hb0
    rw [show -(S + y) = -S - y by ring] at e1
    rw [show -(S + a) = -S - a by ring] at e2
    have p1 := (Real.rpow_pos_of_pos hs0 (1 / 4)).ne'
    have p2 := (Real.rpow_pos_of_pos hb0 (1 / 4)).ne'
    have hpq := (abs_PQ_sub_le hB1 b2 b3 c4 b4 c5 b5).1
    have hph := abs_airyXi_sub_le hM0 (by linarith : M < S) hyM haM
    rw [e1.1, e1.2, e2.1, e2.2]
    set P := airyPs (S + y)
    set Q := airyQs (S + y)
    set Pb := airyPs (S + a)
    set Qb := airyQs (S + a)
    set g := (S + y) ^ (1 / 4 : ℝ) * (S + a) ^ (1 / 4 : ℝ) with hg
    set Δ := airyXi (S + y) - π / 4 - (airyXi (S + a) - π / 4) with hΔ
    have hsp : (√π)⁻¹ * (√π)⁻¹ = 1 / π := by rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, one_div]
    have e : (S + y) * ((√π)⁻¹ * ((S + y) ^ (1 / 4 : ℝ))⁻¹ * P) * ((√π)⁻¹ * ((S + a) ^ (1 / 4 : ℝ))⁻¹ * Pb) +
        (√π)⁻¹ * (S + y) ^ (1 / 4 : ℝ) * Q * ((√π)⁻¹ * (S + a) ^ (1 / 4 : ℝ) * Qb) - 1 / π * (r * Real.cos (r * (y - a))) =
        1 / π * ((g - r) * (Q * Qb) + ((S + y) / g - r) * (P * Pb) + r * (Q * Qb + P * Pb - Real.cos Δ) +
          r * (Real.cos Δ - Real.cos (r * (y - a)))) := by
      rw [← hsp, hg]; field_simp; ring
    have t1 : |(g - r) * (Q * Qb)| ≤ B ^ 2 := by
      rw [abs_mul, abs_mul, sq]
      exact (mul_le_mul g1 (mul_le_mul c3 b3 (abs_nonneg _) (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
    have t2 : |((S + y) / g - r) * (P * Pb)| ≤ B ^ 2 := by
      rw [abs_mul, abs_mul, sq]
      exact (mul_le_mul g2 (mul_le_mul c2 b2 (abs_nonneg _) (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
    have t3 : |r * (Q * Qb + P * Pb - Real.cos Δ)| ≤ 8 * B * K := by
      rw [abs_mul, abs_of_pos hr0]
      calc r * |Q * Qb + P * Pb - Real.cos Δ| ≤ S * (4 * B * (2 * K / S)) := mul_le_mul hrS hpq (abs_nonneg _) hS0.le
        _ = 8 * B * K := by field_simp; ring
    have t4 : |r * (Real.cos Δ - Real.cos (r * (y - a)))| ≤ M := by
      rw [abs_mul, abs_of_pos hr0]
      have h1 : |Real.cos Δ - Real.cos (r * (y - a))| ≤ |Δ - r * (y - a)| := Real.abs_cos_sub_cos_le _ _
      have h2 : |Δ - r * (y - a)| ≤ M / r * 1 := by
        rw [hΔ, show airyXi (S + y) - π / 4 - (airyXi (S + a) - π / 4) - r * (y - a) = airyXi (S + y) - airyXi (S + a) - r * (y - a) by ring]
        exact hph.trans (mul_le_mul_of_nonneg_left hya (by positivity))
      calc r * |Real.cos Δ - Real.cos (r * (y - a))| ≤ r * (M / r * 1) := mul_le_mul_of_nonneg_left (h1.trans h2) hr0.le
        _ = M := by field_simp
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
    have t5 := abs_add_le ((g - r) * (Q * Qb) + ((S + y) / g - r) * (P * Pb) + r * (Q * Qb + P * Pb - Real.cos Δ))
      (r * (Real.cos Δ - Real.cos (r * (y - a))))
    have t6 := abs_add_le ((g - r) * (Q * Qb) + ((S + y) / g - r) * (P * Pb)) (r * (Q * Qb + P * Pb - Real.cos Δ))
    have t7 := abs_add_le ((g - r) * (Q * Qb)) (((S + y) / g - r) * (P * Pb))
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))).trans (by linarith)
  have hmx : x ∈ Icc (a - 1) (a + 1) := by obtain ⟨h1, h2⟩ := abs_le.1 hx; exact ⟨by linarith, by linarith⟩
  have h := (convex_Icc (a - 1) (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (⟨by linarith, by linarith⟩ : a ∈ Icc (a - 1) (a + 1)) hmx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have e0 : airyCD S a a - 1 / π * Real.sin (r * (a - a)) = 0 := by rw [airyCD, sub_self, mul_zero, Real.sin_zero]; ring
  rwa [e0, sub_zero] at h

/-- For every `x`: `airyCD S x a − (1/π)sin(√S(x − a)) → 0`. -/
theorem tendsto_airyCD (x a : ℝ) : Tendsto (fun S : ℝ => airyCD S x a - 1 / π * Real.sin (√S * (x - a))) atTop (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := exists_airy_PQ_le
  have hπ := Real.pi_gt_three
  set M := |x| + |a| with hM
  set B := 1 + K with hB
  have hM0 : 0 ≤ M := by positivity
  have hB1 : 1 ≤ B := by linarith
  have hxM : |x| ≤ M := by linarith [abs_nonneg a]
  have haM : |a| ≤ M := by linarith [abs_nonneg x]
  set ρ : ℝ → ℝ := fun S => ((S + x) / (S + a)) ^ (1 / 4 : ℝ) with hρ
  have hρ1 : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun S : ℝ => (S + x) / (S + a)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun S : ℝ => 1 + (x - a) / (S + a)) atTop (𝓝 (1 + 0)) :=
        (Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id) _).const_add 1
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (-a)] with S hS
      have : S + a ≠ 0 := by linarith
      field_simp; ring
    have h3 := h1.rpow_const (p := (1 / 4 : ℝ)) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h3
  have hρ2 : Tendsto (fun S => (ρ S)⁻¹) atTop (𝓝 1) := by simpa using hρ1.inv₀ one_ne_zero
  have hbd : Tendsto (fun S : ℝ => |ρ S - 1| * B ^ 2 + |(ρ S)⁻¹ - 1| * B ^ 2 + 4 * B * (2 * K / S) + M / √S * |x - a|) atTop (𝓝 0) := by
    have l1 := ((hρ1.sub_const 1).abs).mul_const (B ^ 2)
    have l2 := ((hρ2.sub_const 1).abs).mul_const (B ^ 2)
    have l3 : Tendsto (fun S : ℝ => 4 * B * (2 * K / S)) atTop (𝓝 (4 * B * 0)) := (tendsto_id.const_div_atTop (2 * K)).const_mul _
    have l4 : Tendsto (fun S : ℝ => M / √S * |x - a|) atTop (𝓝 (0 * |x - a|)) := (Real.tendsto_sqrt_atTop.const_div_atTop M).mul_const _
    simpa using ((l1.add l2).add l3).add l4
  refine squeeze_zero_norm' ?_ hbd
  filter_upwards [eventually_ge_atTop (2 * M + 2)] with S hS
  have hS0 : 0 < S := by linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := airy_PQ_facts hK h hM0 hS haM
  obtain ⟨c1, c2, c3, c4, c5⟩ := airy_PQ_facts hK h hM0 hS hxM
  have hs0 : 0 < S + x := by linarith
  have hb0 : 0 < S + a := by linarith
  have e1 := airy_neg_eq_PQ hs0
  have e2 := airy_neg_eq_PQ hb0
  rw [show -(S + x) = -S - x by ring] at e1
  rw [show -(S + a) = -S - a by ring] at e2
  have p1 := (Real.rpow_pos_of_pos hs0 (1 / 4)).ne'
  have p2 := (Real.rpow_pos_of_pos hb0 (1 / 4)).ne'
  have hpq := (abs_PQ_sub_le hB1 b2 b3 c4 b4 c5 b5).2
  have hph := abs_airyXi_sub_le hM0 (by linarith : M < S) hxM haM
  have hρe : ρ S = (S + x) ^ (1 / 4 : ℝ) / (S + a) ^ (1 / 4 : ℝ) := Real.div_rpow hs0.le hb0.le _
  rw [airyCD, e1.1, e1.2, e2.1, e2.2]
  set P := airyPs (S + x)
  set Q := airyQs (S + x)
  set Pb := airyPs (S + a)
  set Qb := airyQs (S + a)
  set Δ := airyXi (S + x) - π / 4 - (airyXi (S + a) - π / 4) with hΔ
  have hsp : (√π)⁻¹ * (√π)⁻¹ = 1 / π := by rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le, one_div]
  have e : (√π)⁻¹ * (S + x) ^ (1 / 4 : ℝ) * Q * ((√π)⁻¹ * ((S + a) ^ (1 / 4 : ℝ))⁻¹ * Pb) -
      (√π)⁻¹ * ((S + x) ^ (1 / 4 : ℝ))⁻¹ * P * ((√π)⁻¹ * (S + a) ^ (1 / 4 : ℝ) * Qb) - 1 / π * Real.sin (√S * (x - a)) =
      1 / π * ((ρ S - 1) * (Q * Pb) + ((ρ S)⁻¹ - 1) * -(P * Qb) + (Q * Pb - P * Qb - Real.sin Δ) +
        (Real.sin Δ - Real.sin (√S * (x - a)))) := by
    rw [← hsp, hρe, inv_div]; field_simp; ring
  have t1 : |(ρ S - 1) * (Q * Pb)| ≤ |ρ S - 1| * B ^ 2 := by
    rw [abs_mul, abs_mul Q, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul c3 b2 (abs_nonneg _) (by linarith)) (abs_nonneg _)
  have t2 : |((ρ S)⁻¹ - 1) * -(P * Qb)| ≤ |(ρ S)⁻¹ - 1| * B ^ 2 := by
    rw [abs_mul, abs_neg, abs_mul P, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul c2 b3 (abs_nonneg _) (by linarith)) (abs_nonneg _)
  have t4 : |Real.sin Δ - Real.sin (√S * (x - a))| ≤ M / √S * |x - a| := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [hΔ, show airyXi (S + x) - π / 4 - (airyXi (S + a) - π / 4) - √S * (x - a) = airyXi (S + x) - airyXi (S + a) - √S * (x - a) by ring]
    exact hph
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  have t5 := abs_add_le ((ρ S - 1) * (Q * Pb) + ((ρ S)⁻¹ - 1) * -(P * Qb) + (Q * Pb - P * Qb - Real.sin Δ))
    (Real.sin Δ - Real.sin (√S * (x - a)))
  have t6 := abs_add_le ((ρ S - 1) * (Q * Pb) + ((ρ S)⁻¹ - 1) * -(P * Qb)) (Q * Pb - P * Qb - Real.sin Δ)
  have t7 := abs_add_le ((ρ S - 1) * (Q * Pb)) (((ρ S)⁻¹ - 1) * -(P * Qb))
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))).trans (by linarith)

/-! ### 1.17.16 -/

/-- Fourier's inversion formula with the kernel `sin(R(x − a))/(π(x − a))`. -/
theorem tendsto_dirichlet_line {φ : ℝ → ℂ} (hφ : Integrable φ) {a δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn φ (Icc (a - δ) (a + δ))) {Lp Lm : ℂ} (hp : Tendsto φ (𝓝[>] a) (𝓝 Lp)) (hm : Tendsto φ (𝓝[<] a) (𝓝 Lm)) :
    Tendsto (fun R : ℝ => ∫ x, φ x * ((1 / π * (Real.sin (R * (x - a)) / (x - a)) : ℝ) : ℂ)) atTop (𝓝 ((Lp + Lm) / 2)) := by
  refine (dlmf_1_14_3 hφ hδ hbv hp hm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [partial_inverse_eq hφ a hR, ← integral_const_mul,
    ← integral_add_left_eq_self (fun x => φ x * ((1 / π * (Real.sin (R * (x - a)) / (x - a)) : ℝ) : ℂ)) a]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [add_sub_cancel_left]
  push_cast
  ring

/-- 1.17.16 with one-sided limits. -/
theorem dlmf_1_17_16_limits {φ : ℝ → ℂ} (hφ : Integrable φ) {a δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn φ (Icc (a - δ) (a + δ))) {Lp Lm : ℂ} (hp : Tendsto φ (𝓝[>] a) (𝓝 Lp)) (hm : Tendsto φ (𝓝[<] a) (𝓝 Lm)) :
    (∀ S : ℝ, IntegrableOn (fun t : ℝ => (Airy.Ai (t - a) : ℂ) * ∫ x, (Airy.Ai (t - x) : ℂ) * φ x) (Ioi (-S))) ∧
    Tendsto (fun S : ℝ => ∫ t in Ioi (-S), (Airy.Ai (t - a) : ℂ) * ∫ x, (Airy.Ai (t - x) : ℂ) * φ x) atTop (𝓝 ((Lp + Lm) / 2)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_airyAi_le
  -- Fubini
  have hF : ∀ S : ℝ, Integrable (Function.uncurry fun (t x : ℝ) => (Airy.Ai (t - a) : ℂ) * ((Airy.Ai (t - x) : ℂ) * φ x))
      ((volume.restrict (Ioi (-S))).prod volume) := fun S => by
    have h1 : Integrable (fun p : ℝ × ℝ => (Airy.Ai (p.1 - a) : ℂ) * φ p.2) ((volume.restrict (Ioi (-S))).prod volume) :=
      Integrable.mul_prod (f := fun t => (Airy.Ai (t - a) : ℂ)) (integrableOn_airy_shift S a).ofReal hφ
    have h2 := h1.bdd_mul (c := K) (f := fun p : ℝ × ℝ => (Airy.Ai (p.1 - p.2) : ℂ))
      (continuous_ofReal.comp (continuous_airyAi_real.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [norm_real]; exact hK _)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]; ring
  have hker : ∀ S x : ℝ, ∫ t in Ioi (-S), (Airy.Ai (t - a) : ℂ) * ((Airy.Ai (t - x) : ℂ) * φ x) =
      φ x * ((∫ t in Ioi (-S), Airy.Ai (t - x) * Airy.Ai (t - a) : ℝ) : ℂ) := fun S x => by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce; push_cast; ring
  have hin : ∀ S t : ℝ, ∫ x, (Airy.Ai (t - a) : ℂ) * ((Airy.Ai (t - x) : ℂ) * φ x) =
      (Airy.Ai (t - a) : ℂ) * ∫ x, (Airy.Ai (t - x) : ℂ) * φ x := fun S t => integral_const_mul _ _
  have hKi : ∀ S : ℝ, Integrable fun x => φ x * ((∫ t in Ioi (-S), Airy.Ai (t - x) * Airy.Ai (t - a) : ℝ) : ℂ) := fun S =>
    (hF S).integral_prod_right.congr (Eventually.of_forall fun x => hker S x)
  refine ⟨fun S => (hF S).integral_prod_left.congr (Eventually.of_forall fun t => hin S t), ?_⟩
  have hswap : ∀ S : ℝ, ∫ t in Ioi (-S), (Airy.Ai (t - a) : ℂ) * ∫ x, (Airy.Ai (t - x) : ℂ) * φ x =
      ∫ x, φ x * ((∫ t in Ioi (-S), Airy.Ai (t - x) * Airy.Ai (t - a) : ℝ) : ℂ) := fun S => by
    rw [← integral_congr_ae (Eventually.of_forall fun x => hker S x), ← integral_integral_swap (hF S)]
    exact integral_congr_ae (Eventually.of_forall fun t => (hin S t).symm)
  -- the difference of the kernels
  set D : ℝ → ℝ → ℝ := fun S x => 1 / π * (Real.sin (√S * (x - a)) / (x - a)) with hD
  have hDi : ∀ S : ℝ, Integrable fun x => φ x * (D S x : ℂ) := fun S => by
    refine Integrable.mul_bdd (c := 1 / π * |√S|) hφ ?_ (Eventually.of_forall fun y => ?_)
    · exact (by fun_prop : Measurable fun x : ℝ => ((1 / π * (Real.sin (√S * (x - a)) / (x - a)) : ℝ) : ℂ)).aestronglyMeasurable
    · rw [hD, norm_real, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / π)]
      exact mul_le_mul_of_nonneg_left (abs_sinc_le _ _) (by positivity)
  have hkd : ∀ S x : ℝ, x ≠ a → (∫ t in Ioi (-S), Airy.Ai (t - x) * Airy.Ai (t - a)) - D S x =
      (airyCD S x a - 1 / π * Real.sin (√S * (x - a))) / (x - a) := fun S x hx => by
    have hxa : x - a ≠ 0 := sub_ne_zero.2 hx
    rw [← integral_airy_kernel, hD]; field_simp
  obtain ⟨C₁, S₀, hC1, h1⟩ := airyCD_near a
  obtain ⟨C₂, hC2, h2⟩ := airyCD_far
  have hne : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
  have hdiff : Tendsto (fun S : ℝ => ∫ x, φ x * (((∫ t in Ioi (-S), Airy.Ai (t - x) * Airy.Ai (t - a)) - D S x : ℝ) : ℂ)) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (C₁ + C₂ + 1) * ‖φ x‖) ?_ ?_ (hφ.norm.const_mul _) ?_
    · refine Eventually.of_forall fun S => (((hKi S).sub (hDi S)).congr (Eventually.of_forall fun x => ?_)).aestronglyMeasurable
      simp only [Pi.sub_apply]; push_cast; ring
    · filter_upwards [eventually_ge_atTop S₀] with S hS
      filter_upwards [hne] with x hx
      have hxa : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hx)
      rw [norm_mul, norm_real, hkd S x hx, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ hxa]
      rcases le_total |x - a| 1 with h | h
      · refine (h1 S hS x h).trans (mul_le_mul_of_nonneg_right (by linarith) hxa.le)
      · have b1 := h2 S x a h
        have b2 : |1 / π * Real.sin (√S * (x - a))| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three]))).trans
            (Real.abs_sin_le_one _)
        have b3 := abs_sub (airyCD S x a) (1 / π * Real.sin (√S * (x - a)))
        nlinarith [mul_nonneg hC1 hxa.le]
    · filter_upwards [hne] with x hx
      have h3 := ((tendsto_airyCD x a).div_const (x - a))
      rw [zero_div] at h3
      have h4 := ((continuous_ofReal.tendsto 0).comp h3).const_mul (φ x)
      rw [ofReal_zero, mul_zero] at h4
      refine h4.congr fun S => ?_
      simp only [Function.comp]
      rw [hkd S x hx]
  rw [integral_zero] at hdiff
  have h := hdiff.add ((tendsto_dirichlet_line hφ hδ hbv hp hm).comp Real.tendsto_sqrt_atTop)
  rw [zero_add] at h
  refine h.congr fun S => ?_
  rw [hswap, Function.comp, ← integral_add ?_ (hDi S)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce; push_cast; ring
  · refine ((hKi S).sub (hDi S)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; push_cast; ring

/-- **DLMF 1.17.16**: `lim_{S → ∞}∫_{−S}^∞ Ai(t − a)(∫Ai(t − x)φ(x)dx)dt = φ(a)`, if `φ` is integrable on `ℝ`, has bounded variation near
`a` and is continuous at `a`; the integrals over `(−S, ∞)` converge absolutely. -/
theorem dlmf_1_17_16 {φ : ℝ → ℂ} (hφ : Integrable φ) {a δ : ℝ} (hδ : 0 < δ) (hbv : BoundedVariationOn φ (Icc (a - δ) (a + δ)))
    (hc : ContinuousAt φ a) :
    (∀ S : ℝ, IntegrableOn (fun t : ℝ => (Airy.Ai (t - a) : ℂ) * ∫ x, (Airy.Ai (t - x) : ℂ) * φ x) (Ioi (-S))) ∧
    Tendsto (fun S : ℝ => ∫ t in Ioi (-S), (Airy.Ai (t - a) : ℂ) * ∫ x, (Airy.Ai (t - x) : ℂ) * φ x) atTop (𝓝 (φ a)) := by
  have h := dlmf_1_17_16_limits hφ hδ hbv (hc.tendsto.mono_left nhdsWithin_le_nhds) (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [add_self_div_two] at h

end Azurite.DLMF
