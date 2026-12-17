/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8CaseII
public import Azurite.Texts.DLMF.Chapter9.SeriesValues
public import Azurite.Texts.DLMF.Chapter9.Section7Stieltjes
public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter9.Section12ZerosGi

@[expose] public section

/-!
# DLMF 2.8.19: `c = −0.36604…`, the root of `Ai(x) = Bi(x)` of smallest absolute value

`Ai − Bi` is strictly decreasing on `[−1/2, ∞)`: on `x ≥ 0` because `Ai′ < 0 < Bi′`, on
`[−1/2, 0]` because `Ai′ − Bi′ = (1 − √3)c₁ f′ − (1 + √3)c₂ g′` with `f′ ≥ 0` and `g′ > 0` there
(mean value theorem with `f″ = xf`, `g″ = xg` and the first terms of the series). Its sign change
between `−0.36605` and `−0.36604` is checked on certified rational enclosures (`aiQ`, `biQ`).
With `c` in hand, 2.8.20–2.8.21 hold unconditionally (`dlmf_2_8_20_21`).
-/

open Set

namespace Azurite.DLMF

/-- `f > 0` on `[−1/2, 1/2]`. -/
theorem airyF_pos_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : 0 < Airy.f x := by
  have h3 : |x| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hb := Airy.abs_f_sub_sum_le (x := x) (K := 1) (by norm_num; linarith)
  simp only [Finset.sum_range_one, Airy.fTerm, Airy.fDen, Finset.prod_range_one,
    Finset.range_zero, Finset.prod_empty] at hb
  rw [abs_div, abs_pow] at hb
  norm_num at hb
  have := abs_le.1 hb
  nlinarith [this.1, h3, abs_nonneg x]

/-- `|g| ≤ 2|x|` on `|x| ≤ 1`. -/
theorem abs_airyG_le {x : ℝ} (hx : |x| ≤ 1) : |Airy.g x| ≤ 2 * |x| := by
  have h3 : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hb := Airy.abs_g_sub_sum_le (x := x) (K := 0) (by norm_num; linarith)
  simpa [Airy.gTerm, Airy.gDen] using hb

/-- `f′ ≥ 0` on `[−1/2, 0]`. -/
theorem airyFD_nonneg {x : ℝ} (hx : -1 / 2 ≤ x) (hx0 : x ≤ 0) : 0 ≤ Airy.fD x := by
  rcases hx0.lt_or_eq with hlt | rfl
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Airy.fD (fun t => t * Airy.f t) hlt
      (fun t _ => (Airy.hasDerivAt_fD t).continuousAt.continuousWithinAt)
      (fun t _ => Airy.hasDerivAt_fD t)
    have hf := airyF_pos_of_abs_le (x := ξ) (by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2])
    rw [Airy.fD_zero, eq_div_iff (by linarith)] at he
    have h1 : ξ * Airy.f ξ < 0 := mul_neg_of_neg_of_pos hξ.2 hf
    have h2 : ξ * Airy.f ξ * (0 - x) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  · simp

/-- `g′ > 0` on `[−1/2, 0]`. -/
theorem airyGD_pos {x : ℝ} (hx : -1 / 2 ≤ x) (hx0 : x ≤ 0) : 0 < Airy.gD x := by
  rcases hx0.lt_or_eq with hlt | rfl
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Airy.gD (fun t => t * Airy.g t) hlt
      (fun t _ => (Airy.hasDerivAt_gD t).continuousAt.continuousWithinAt)
      (fun t _ => Airy.hasDerivAt_gD t)
    have hξa : |ξ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
    have hg := abs_airyG_le (x := ξ) (by linarith)
    have hprod : |ξ * Airy.g ξ| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |ξ| * |Airy.g ξ| ≤ (1 / 2) * (2 * (1 / 2)) := by
            apply mul_le_mul hξa (hg.trans (by linarith)) (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by norm_num
    rw [Airy.gD_zero, eq_div_iff (by linarith)] at he
    have := (abs_le.1 hprod).2
    nlinarith [hξ.2, hξ.1]
  · simp

/-- `(Ai − Bi)′ < 0` on `(−1/2, ∞)`. -/
theorem airyAiD_sub_BiD_neg {x : ℝ} (hx : -1 / 2 < x) : Airy.AiD x - Airy.BiD x < 0 := by
  rcases le_or_gt 0 x with h0 | h0
  · linarith [airyAiD_neg_of_nonneg h0, airyBiD_pos_of_nonneg h0]
  · have e : Airy.AiD x - Airy.BiD x =
        Airy.c₁ * Airy.fD x * (1 - Real.sqrt 3) - Airy.c₂ * Airy.gD x * (1 + Real.sqrt 3) := by
      rw [Airy.AiD, Airy.BiD]; ring
    have hs : 1 < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : Airy.c₁ * Airy.fD x * (1 - Real.sqrt 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg Airy.c₁_pos.le (airyFD_nonneg hx.le h0.le)) (by linarith)
    have h2 : 0 < Airy.c₂ * Airy.gD x * (1 + Real.sqrt 3) :=
      mul_pos (mul_pos Airy.c₂_pos (airyGD_pos hx.le h0.le)) (by linarith)
    linarith

/-- `Ai − Bi` is strictly decreasing on `[−1/2, ∞)`. -/
theorem airyAi_sub_Bi_strictAntiOn : StrictAntiOn (fun x => Airy.Ai x - Airy.Bi x) (Ici (-1 / 2)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (continuous_airyAi_real.sub continuous_airyBi_real).continuousOn
    (fun x _ => ((Airy.hasDerivAt_Ai x).sub (Airy.hasDerivAt_Bi x)).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact airyAiD_sub_BiD_neg hx

set_option maxRecDepth 100000 in
theorem airy_root_low_check :
    qin (qsub (aiQ (-36605) 100000 8) (biQ (-36605) 100000 8)) 0 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem airy_root_high_check :
    qin (qsub (aiQ (-36604) 100000 8) (biQ (-36604) 100000 8)) (-1) 0 = true := by
  decide +kernel

/-- **DLMF 2.8.19**: `c = −0.36604…` is the root of `Ai(x) = Bi(x)` of smallest absolute value
(every other root `x` has `|x| > |c|`); moreover `Ai(c) = Bi(c) > 0`. -/
theorem dlmf_2_8_19 :
    ∃ c : ℝ, Airy.Ai c = Airy.Bi c ∧ -0.36605 < c ∧ c < -0.36604 ∧
      (∀ x : ℝ, Airy.Ai x = Airy.Bi x → x ≠ c → |c| < |x|) ∧ 0 < Airy.Ai c := by
  have hl := QI.of_qin (QI.sub (mem_aiQ (m := -36605) (q := 100000) (K := 8) (by norm_num)
    (by decide)) (mem_biQ (by norm_num) (by decide))) airy_root_low_check
  have hr := QI.of_qin (QI.sub (mem_aiQ (m := -36604) (q := 100000) (K := 8) (by norm_num)
    (by decide)) (mem_biQ (by norm_num) (by decide))) airy_root_high_check
  have el : ((-36605 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = -0.36605 := by norm_num
  have er : ((-36604 : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) = -0.36604 := by norm_num
  rw [el] at hl
  rw [er] at hr
  push_cast at hl hr
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' (by norm_num : (-0.36605 : ℝ) ≤ -0.36604)
    (continuous_airyAi_real.sub continuous_airyBi_real).continuousOn
    (show (0 : ℝ) ∈ Ioo (Airy.Ai (-0.36604) - Airy.Bi (-0.36604))
      (Airy.Ai (-0.36605) - Airy.Bi (-0.36605)) from ⟨hr.2, hl.1⟩)
  simp only [Pi.sub_apply] at hc0
  have hceq : Airy.Ai c = Airy.Bi c := sub_eq_zero.1 hc0
  refine ⟨c, hceq, hc.1, hc.2, fun x hx hxc => ?_, ?_⟩
  · by_contra hle
    push Not at hle
    rw [abs_of_neg (by linarith [hc.2] : c < 0)] at hle
    have hxge : c ≤ x := by linarith [neg_abs_le x]
    have hcx : c < x := lt_of_le_of_ne hxge (Ne.symm hxc)
    have hcI : c ∈ Ici (-1 / 2 : ℝ) := by simp only [mem_Ici]; linarith [hc.1]
    have hxI : x ∈ Ici (-1 / 2 : ℝ) := by simp only [mem_Ici]; linarith [hc.1]
    have := airyAi_sub_Bi_strictAntiOn hcI hxI hcx
    simp only at this
    rw [hc0, sub_eq_zero.2 hx] at this
    exact lt_irrefl _ this
  · rw [hceq]; exact airyBi_pos_of_ge (by linarith [hc.1])

/-- **DLMF 2.8.20–2.8.21** with the `c` of 2.8.19: the envelopes `envAi`, `envBi` of `Ai`, `Bi` are
continuous. -/
theorem dlmf_2_8_20_21 :
    ∃ c : ℝ, -0.36605 < c ∧ c < -0.36604 ∧ Airy.Ai c = Airy.Bi c ∧
      Continuous (envAi Airy.Ai Airy.Bi c) ∧ Continuous (envBi Airy.Ai Airy.Bi c) := by
  obtain ⟨c, hc, h1, h2, -, hpos⟩ := dlmf_2_8_19
  exact ⟨c, h1, h2, hc,
    envAi_envBi_continuous continuous_airyAi_real continuous_airyBi_real hc hpos.le⟩

end Azurite.DLMF
