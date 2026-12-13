/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13FresnelOct

@[expose] public section

/-!
# §7.13(iii): from the localization to `x_n`, `y_n`

The real and imaginary parts of the localization of `Section13FresnelLoc` are

* `2xy = α(ρ) + O(ρ⁻²)`,
* `x² − y² = p − (2/π)θ + 2/(π²ρ²) + O(ρ⁻⁴)`,

with `ρ = |z|`, `θ = ph z`, `sin θ = y/ρ`. Solving for `x, y` with `λ = √p` and
`α = (2/π) ln(πλ)` gives (`fres_real`)

* `x = λ + (α² − 4α/π + 8/π²)/(8λ³) + O((1 + α)/λ⁵)`,
* `y = α/(2λ) + O(λ⁻³)`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- Crude bounds: `x ≥ ρ/2`, `y ≤ A/ρ`, `θ ≤ 2A/ρ²`, `|ρ² − p| ≤ 5A²/ρ²`, `|x² − p| ≤ 4A²/ρ²`,
with `A = 1 + a`. -/
theorem fres_crude {x y ρ θ p a K : ℝ} (hy : 0 < y) (hxy : y < x) (hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2 * (y / ρ)) (ha0 : 0 ≤ a)
    (hρ : 64 ≤ ρ) (hK : K ≤ ρ)
    (hIm : |2 * x * y - a + 2 / π ^ 3 * (x ^ 2 - y ^ 2) / ρ ^ 4 + 4 / π ^ 2 * (x * y) / ρ ^ 4| ≤
      K / ρ ^ 4)
    (hRe : |x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / π ^ 2 * (x ^ 2 - y ^ 2) / ρ ^ 4 +
      4 / π ^ 3 * (x * y) / ρ ^ 4| ≤ K / ρ ^ 4) :
    ρ / 2 ≤ x ∧ x ≤ ρ ∧ |2 * x * y - a| ≤ 1 / ρ ^ 2 ∧ y ≤ (1 + a) / ρ ∧
      θ ≤ 2 * (1 + a) / ρ ^ 2 ∧ |ρ ^ 2 - p| ≤ 5 * (1 + a) ^ 2 / ρ ^ 2 ∧
      |x ^ 2 - p| ≤ 4 * (1 + a) ^ 2 / ρ ^ 2 := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hρ0 : 0 < ρ := by linarith
  set A := 1 + a with hA_def
  have hA1 : 1 ≤ A := by linarith
  have hx0 : 0 < x := by linarith
  have hx2 : ρ ^ 2 ≤ 2 * x ^ 2 := by nlinarith
  have hxρ : x ≤ ρ := by nlinarith
  have hx : ρ / 2 ≤ x := by nlinarith
  have hyρ : y ≤ ρ := by nlinarith
  have hρ2' : 0 < ρ ^ 2 := by positivity
  have hρ4 : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
  -- the `ρ⁻⁴` terms
  have hw : |x ^ 2 - y ^ 2| ≤ ρ ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have hxy2 : x * y ≤ ρ ^ 2 / 2 := by nlinarith [sq_nonneg (x - y)]
  have hxy0 : 0 < x * y := by positivity
  have hπ3' : 27 ≤ π ^ 3 := by nlinarith
  have hπ2' : 9 ≤ π ^ 2 := by nlinarith
  have u1 : |2 / π ^ 3 * (x ^ 2 - y ^ 2) / ρ ^ 4| ≤ 1 / 10 * (1 / ρ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π ^ 3),
      abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 4), div_le_iff₀ (by positivity), hρ4]
    have : 2 / π ^ 3 ≤ 2 / 27 := by gcongr
    have : 2 / π ^ 3 * |x ^ 2 - y ^ 2| ≤ 2 / 27 * ρ ^ 2 := by gcongr
    have : 1 / 10 * (1 / ρ ^ 2) * (ρ ^ 2 * ρ ^ 2) = ρ ^ 2 / 10 := by field_simp
    linarith [hρ2']
  have u2 : |4 / π ^ 2 * (x * y) / ρ ^ 4| ≤ 1 / 4 * (1 / ρ ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 / π ^ 2 * (x * y)),
      abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 4), div_le_iff₀ (by positivity), hρ4]
    have : 4 / π ^ 2 ≤ 4 / 9 := by gcongr
    have : 4 / π ^ 2 * (x * y) ≤ 4 / 9 * (ρ ^ 2 / 2) := by gcongr
    have : 1 / 4 * (1 / ρ ^ 2) * (ρ ^ 2 * ρ ^ 2) = ρ ^ 2 / 4 := by field_simp
    linarith [hρ2']
  have u3 : |2 / π ^ 2 * (x ^ 2 - y ^ 2) / ρ ^ 4| ≤ 1 / 4 * (1 / ρ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 4), div_le_iff₀ (by positivity), hρ4]
    have : 2 / π ^ 2 ≤ 2 / 9 := by gcongr
    have : 2 / π ^ 2 * |x ^ 2 - y ^ 2| ≤ 2 / 9 * ρ ^ 2 := by gcongr
    have : 1 / 4 * (1 / ρ ^ 2) * (ρ ^ 2 * ρ ^ 2) = ρ ^ 2 / 4 := by field_simp
    linarith [hρ2']
  have u4 : |4 / π ^ 3 * (x * y) / ρ ^ 4| ≤ 1 / 10 * (1 / ρ ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 / π ^ 3 * (x * y)),
      abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 4), div_le_iff₀ (by positivity), hρ4]
    have : 4 / π ^ 3 ≤ 4 / 27 := by gcongr
    have : 4 / π ^ 3 * (x * y) ≤ 4 / 27 * (ρ ^ 2 / 2) := by gcongr
    have : 1 / 10 * (1 / ρ ^ 2) * (ρ ^ 2 * ρ ^ 2) = ρ ^ 2 / 10 := by field_simp
    linarith [hρ2']
  have uK : K / ρ ^ 4 ≤ 1 / 64 * (1 / ρ ^ 2) := by
    rw [div_le_iff₀ (by positivity), hρ4]
    have : 1 / 64 * (1 / ρ ^ 2) * (ρ ^ 2 * ρ ^ 2) = ρ ^ 2 / 64 := by field_simp
    have : 64 * ρ ≤ ρ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hρ hρ0.le
    linarith
  have hr0 : 0 < 1 / ρ ^ 2 := by positivity
  have hr1 : 1 / ρ ^ 2 ≤ 1 / 4096 := by
    rw [div_le_div_iff₀ hρ2' (by norm_num)]; nlinarith
  -- imaginary part
  obtain ⟨i1, i2⟩ := abs_le.1 hIm
  obtain ⟨v1, v2⟩ := abs_le.1 u1
  obtain ⟨v3, v4⟩ := abs_le.1 u2
  obtain ⟨v5, v6⟩ := abs_le.1 u3
  obtain ⟨v7, v8⟩ := abs_le.1 u4
  have hI : |2 * x * y - a| ≤ 1 / ρ ^ 2 := by
    rw [abs_le]
    constructor <;> linarith only [i1, i2, v1, v2, v3, v4, uK, hr0]
  have h2xy : 2 * x * y ≤ A := by
    have := (abs_le.1 hI).2; linarith only [this, hr1, hA_def]
  have hyA : y ≤ A / ρ := by
    rw [le_div_iff₀ hρ0]; nlinarith only [h2xy, hx, hy]
  have hθA : θ ≤ 2 * A / ρ ^ 2 := by
    have h1 : y / ρ ≤ A / ρ ^ 2 := by
      rw [div_le_div_iff₀ hρ0 hρ2']; rw [le_div_iff₀ hρ0] at hyA
      have : y * ρ * ρ ≤ A * ρ := by nlinarith only [hyA, hρ0]
      linarith only [this]
    have h2 : 0 ≤ y / ρ := by positivity
    have h3 : π / 2 * (y / ρ) ≤ 2 * (y / ρ) := by nlinarith only [h2, hπ4]
    have e : 2 * A / ρ ^ 2 = 2 * (A / ρ ^ 2) := by ring
    linarith only [hθ1, h1, h3, e]
  -- real part
  have hy2 : y ^ 2 ≤ A ^ 2 / ρ ^ 2 := by
    have : y ^ 2 ≤ (A / ρ) ^ 2 := pow_le_pow_left₀ hy.le hyA 2
    rwa [div_pow] at this
  have hθ' : 2 / π * θ ≤ 2 * A / ρ ^ 2 := by
    have : 2 / π ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc 2 / π * θ ≤ 1 * θ := by gcongr
      _ ≤ 2 * A / ρ ^ 2 := by linarith only [hθA]
  have hAA : A / ρ ^ 2 ≤ A ^ 2 / ρ ^ 2 := by gcongr; nlinarith only [hA1]
  have h1A : 1 / ρ ^ 2 ≤ A / ρ ^ 2 := by gcongr
  have e2 : 2 * A / ρ ^ 2 = 2 * (A / ρ ^ 2) := by ring
  obtain ⟨r1, r2⟩ := abs_le.1 hRe
  have hθ'0 : 0 ≤ 2 / π * θ := by positivity
  have hw' : |x ^ 2 - y ^ 2 - p| ≤ 3 * (A / ρ ^ 2) := by
    rw [abs_le]
    constructor <;> linarith only [r1, r2, v5, v6, v7, v8, uK, hθ', hθ'0, e2, h1A, hr0]
  refine ⟨hx, hxρ, hI, hyA, hθA, ?_, ?_⟩
  · have e : ρ ^ 2 - p = (x ^ 2 - y ^ 2 - p) + 2 * y ^ 2 := by rw [hρ2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * y ^ 2)]
    have : 5 * A ^ 2 / ρ ^ 2 = 5 * (A ^ 2 / ρ ^ 2) := by ring
    linarith only [hw', hy2, hAA, this]
  · have e : x ^ 2 - p = (x ^ 2 - y ^ 2 - p) + y ^ 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2)]
    have : 4 * A ^ 2 / ρ ^ 2 = 4 * (A ^ 2 / ρ ^ 2) := by ring
    linarith only [hw', hy2, hAA, this]

theorem abs_log_le_of {u c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hu : c ≤ u) :
    |Real.log u| ≤ |u - 1| / c := by
  have hu0 : 0 < u := lt_of_lt_of_le hc hu
  rcases le_or_gt 1 u with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith), le_div_iff₀ hc]
    have := Real.log_le_sub_one_of_pos hu0
    nlinarith [Real.log_nonneg h]
  · rw [abs_of_neg (Real.log_neg hu0 h), abs_of_neg (by linarith), le_div_iff₀ hc]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hu0)
    rw [Real.log_inv] at h1
    have h2 : u⁻¹ - 1 = (1 - u) / u := by field_simp
    rw [h2] at h1
    have h3 : (1 - u) / u ≤ (1 - u) / c := div_le_div_of_nonneg_left (by linarith) hc hu
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) hc.le
    rw [div_mul_cancel₀ _ hc.ne'] at h4
    linarith

/-- From `ρ` to `λ = √p`: `|ρ² − p| ≤ 1/ρ`, `ρ²/2 ≤ p ≤ 2ρ²`, `|α(ρ) − α(λ)| ≤ 7A²/ρ⁴`,
`0 ≤ α(λ) ≤ A ≤ 2(1 + α(λ))`. -/
theorem fres_lam {x ρ p a : ℝ} (ha : a = fresAlpha ρ) (ha0 : 0 ≤ a) (hρ : 64 ≤ ρ)
    (hA : 64 * (1 + a) ^ 3 ≤ ρ) (hρp : |ρ ^ 2 - p| ≤ 5 * (1 + a) ^ 2 / ρ ^ 2)
    (hxp : |x ^ 2 - p| ≤ 4 * (1 + a) ^ 2 / ρ ^ 2) :
    |ρ ^ 2 - p| ≤ 1 / ρ ∧ |x ^ 2 - p| ≤ 1 / ρ ∧ ρ ^ 2 / 2 ≤ p ∧ p ≤ 2 * ρ ^ 2 ∧
      |a - fresAlpha √p| ≤ 7 * (1 + a) ^ 2 / ρ ^ 4 ∧ 0 ≤ fresAlpha √p ∧
      fresAlpha √p ≤ 1 + a ∧ 1 + a ≤ 2 * (1 + fresAlpha √p) := by
  have hπ := Real.pi_gt_three
  have hρ0 : 0 < ρ := by linarith
  set A := 1 + a with hA_def
  have hA1 : 1 ≤ A := by linarith
  have hA2 : 64 * A ^ 2 ≤ ρ := by nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h5 : 5 * A ^ 2 / ρ ^ 2 ≤ 1 / ρ := by
    rw [div_le_div_iff₀ hρ2 hρ0]; nlinarith
  have h4 : 4 * A ^ 2 / ρ ^ 2 ≤ 1 / ρ := by
    rw [div_le_div_iff₀ hρ2 hρ0]; nlinarith
  have hr : 1 / ρ ≤ 1 / 64 := by rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
  have hρp' := hρp.trans h5
  have hρ4096 : 4096 ≤ ρ ^ 2 := by nlinarith
  obtain ⟨q1, q2⟩ := abs_le.1 hρp'
  have hp1 : ρ ^ 2 / 2 ≤ p := by linarith
  have hp2 : p ≤ 2 * ρ ^ 2 := by linarith
  have hp0 : 0 < p := by linarith
  have hlog : |a - fresAlpha √p| ≤ 7 * A ^ 2 / ρ ^ 4 := by
    have hsp : 0 < √p := Real.sqrt_pos.2 hp0
    have e : a - fresAlpha √p = 1 / π * Real.log (ρ ^ 2 / p) := by
      rw [ha, fresAlpha, fresAlpha, ← mul_sub, ← Real.log_div (by positivity) (by positivity),
        show π * ρ / (π * √p) = ρ / √p by field_simp,
        show ρ ^ 2 / p = (ρ / √p) ^ 2 by rw [div_pow, Real.sq_sqrt hp0.le], Real.log_pow]
      push_cast; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have hu : (1 : ℝ) / 2 ≤ ρ ^ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    have hl := abs_log_le_of (by norm_num) (by norm_num) hu
    have hu1 : |ρ ^ 2 / p - 1| ≤ 10 * A ^ 2 / ρ ^ 4 := by
      rw [show ρ ^ 2 / p - 1 = (ρ ^ 2 - p) / p by field_simp, abs_div, abs_of_pos hp0,
        div_le_div_iff₀ hp0 (by positivity)]
      have : |ρ ^ 2 - p| * ρ ^ 2 ≤ 5 * A ^ 2 := by
        rw [le_div_iff₀ hρ2] at hρp; exact hρp
      nlinarith [abs_nonneg (ρ ^ 2 - p)]
    have : |Real.log (ρ ^ 2 / p)| ≤ 20 * A ^ 2 / ρ ^ 4 := by
      refine hl.trans ?_
      rw [div_le_iff₀ (by norm_num)]
      have e2 : 20 * A ^ 2 / ρ ^ 4 * (1 / 2) = 10 * A ^ 2 / ρ ^ 4 := by ring
      linarith
    calc 1 / π * |Real.log (ρ ^ 2 / p)| ≤ 1 / 3 * (20 * A ^ 2 / ρ ^ 4) := by
          gcongr
      _ ≤ 7 * A ^ 2 / ρ ^ 4 := by
          have : 0 ≤ A ^ 2 / ρ ^ 4 := by positivity
          have e1 : 1 / 3 * (20 * A ^ 2 / ρ ^ 4) = 20 / 3 * (A ^ 2 / ρ ^ 4) := by ring
          have e2 : 7 * A ^ 2 / ρ ^ 4 = 7 * (A ^ 2 / ρ ^ 4) := by ring
          linarith
  have hsmall : 7 * A ^ 2 / ρ ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ρ ≤ ρ ^ 4 := by nlinarith
    nlinarith
  have hα0 : 0 ≤ fresAlpha √p := by
    unfold fresAlpha
    have : 1 ≤ π * √p := by
      have : 1 ≤ √p := Real.one_le_sqrt.2 (by linarith)
      nlinarith
    have := Real.log_nonneg this
    positivity
  obtain ⟨l1, l2⟩ := abs_le.1 hlog
  refine ⟨hρp', hxp.trans h4, hp1, hp2, hlog, hα0, by linarith, by linarith⟩

theorem fx_theta {θ ρ A : ℝ} (hρ : 64 ≤ ρ) (hA : 64 * A ^ 3 ≤ ρ) (hθ0 : 0 < θ)
    (hθA : θ ≤ 2 * A / ρ ^ 2) : θ ^ 3 ≤ 1 / ρ ^ 4 := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : θ ^ 3 ≤ (2 * A / ρ ^ 2) ^ 3 := pow_le_pow_left₀ hθ0.le hθA 3
  refine h1.trans ?_
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h8 : 8 * A ^ 3 ≤ ρ ^ 2 := by nlinarith
  have e : (2 * A) ^ 3 * ρ ^ 4 = 8 * A ^ 3 * ρ ^ 4 := by ring
  rw [e, show 1 * (ρ ^ 2) ^ 3 = ρ ^ 2 * ρ ^ 4 by ring]
  exact mul_le_mul_of_nonneg_right h8 (by positivity)

theorem fx_rem {x y ρ θ p K A : ℝ} (hy : 0 < y) (hx0 : 0 < x) (hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2)
    (hρ0 : 0 < ρ) (hy21 : y ^ 2 ≤ 1) (hxyA : 2 * x * y ≤ A)
    (hRe : |x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / π ^ 2 * (x ^ 2 - y ^ 2) / ρ ^ 4 +
      4 / π ^ 3 * (x * y) / ρ ^ 4| ≤ K / ρ ^ 4) :
    |x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / (π ^ 2 * ρ ^ 2)| ≤ (K + 1 + A) / ρ ^ 4 := by
  have hπ := Real.pi_gt_three
  set w := x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / π ^ 2 * (x ^ 2 - y ^ 2) / ρ ^ 4 +
    4 / π ^ 3 * (x * y) / ρ ^ 4 with hw
  have e : x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / (π ^ 2 * ρ ^ 2) =
      w - 4 / π ^ 2 * y ^ 2 / ρ ^ 4 - 4 / π ^ 3 * (x * y) / ρ ^ 4 := by
    have key : 2 / (π ^ 2 * ρ ^ 2) = 2 / π ^ 2 * (x ^ 2 + y ^ 2) / ρ ^ 4 := by
      rw [← hρ2]; field_simp
    rw [hw, key]; ring
  rw [e]
  have b1 : |4 / π ^ 2 * y ^ 2 / ρ ^ 4| ≤ 1 / ρ ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    have : 4 / π ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    nlinarith [sq_nonneg y]
  have b2 : |4 / π ^ 3 * (x * y) / ρ ^ 4| ≤ A / ρ ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    have : 4 / π ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    nlinarith [mul_pos hx0 hy]
  have a1 := abs_sub (w - 4 / π ^ 2 * y ^ 2 / ρ ^ 4) (4 / π ^ 3 * (x * y) / ρ ^ 4)
  have a2 := abs_sub w (4 / π ^ 2 * y ^ 2 / ρ ^ 4)
  have e2 : (K + 1 + A) / ρ ^ 4 = K / ρ ^ 4 + 1 / ρ ^ 4 + A / ρ ^ 4 := by ring
  linarith

theorem fx_inv {ρ p A : ℝ} (hρ0 : 0 < ρ) (hp0 : 0 < p) (hp1 : ρ ^ 2 / 2 ≤ p) (hA2 : 64 * A ^ 2 ≤ ρ)
    (hρρ : ρ ≤ ρ ^ 2) (hρp : |ρ ^ 2 - p| ≤ 5 * A ^ 2 / ρ ^ 2) :
    |1 / ρ ^ 2 - 1 / p| ≤ 1 / ρ ^ 4 := by
  have hρ2' : 0 < ρ ^ 2 := by positivity
  rw [div_sub_div _ _ hρ2'.ne' hp0.ne', abs_div, abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 2 * p),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : |1 * p - ρ ^ 2 * 1| = |ρ ^ 2 - p| := by rw [abs_sub_comm]; ring_nf
  rw [this]
  have h5 : |ρ ^ 2 - p| * ρ ^ 2 ≤ 5 * A ^ 2 := by rwa [le_div_iff₀ hρ2'] at hρp
  have h10 : 10 * A ^ 2 ≤ ρ ^ 2 := by nlinarith
  have h6 : |ρ ^ 2 - p| * ρ ^ 4 ≤ 5 * A ^ 2 * ρ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h5 hρ2'.le
    calc |ρ ^ 2 - p| * ρ ^ 4 = |ρ ^ 2 - p| * ρ ^ 2 * ρ ^ 2 := by ring
      _ ≤ _ := this
  have h7 : 5 * A ^ 2 * ρ ^ 2 ≤ ρ ^ 2 * (ρ ^ 2 / 2) := by nlinarith
  have h8 : ρ ^ 2 * (ρ ^ 2 / 2) ≤ 1 * (ρ ^ 2 * p) := by nlinarith
  linarith

theorem fx_s4 {x y ρ p α A : ℝ} (hρ0 : 0 < ρ) (hx : ρ / 2 ≤ x) (hp0 : 0 < p)
    (hp1 : ρ ^ 2 / 2 ≤ p) (hp2 : p ≤ 2 * ρ ^ 2) (hα0 : 0 ≤ α) (hαA : α ≤ A)
    (hd : |2 * x * y - α| ≤ 2 / ρ ^ 2) (hpxρ : |p - x * ρ| ≤ 6 * A ^ 2 / ρ ^ 2)
    (hA3 : 6 * A ^ 3 ≤ ρ ^ 2) :
    |y / ρ - α / (2 * p)| ≤ 10 / ρ ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hρ2' : 0 < ρ ^ 2 := by positivity
  have e : y / ρ - α / (2 * p) =
      ((2 * x * y - α) * p + α * (p - x * ρ)) / (2 * x * ρ * p) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * x * ρ * p),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have n1 : |(2 * x * y - α) * p| ≤ 4 := by
    rw [abs_mul, abs_of_pos hp0]
    calc |2 * x * y - α| * p ≤ 2 / ρ ^ 2 * (2 * ρ ^ 2) := by gcongr
      _ = 4 := by field_simp; ring
  have n2 : |α * (p - x * ρ)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hα0]
    have hA0 : 0 ≤ A := hα0.trans hαA
    calc α * |p - x * ρ| ≤ A * (6 * A ^ 2 / ρ ^ 2) := by gcongr
      _ ≤ 1 := by
          rw [show A * (6 * A ^ 2 / ρ ^ 2) = 6 * A ^ 3 / ρ ^ 2 by ring, div_le_one hρ2']
          exact hA3
  have hD : ρ ^ 4 / 2 ≤ 2 * x * ρ * p := by
    have : ρ / 2 * ρ * (ρ ^ 2 / 2) ≤ x * ρ * p := by gcongr
    nlinarith
  have := abs_add_le ((2 * x * y - α) * p) (α * (p - x * ρ))
  have h5 : |(2 * x * y - α) * p + α * (p - x * ρ)| ≤ 5 := by linarith
  calc |(2 * x * y - α) * p + α * (p - x * ρ)| * ρ ^ 4 ≤ 5 * ρ ^ 4 := by gcongr
    _ ≤ 10 * (2 * x * ρ * p) := by linarith

theorem fx_s5 {x y ρ p α A : ℝ} (hy : 0 < y) (hρ0 : 0 < ρ) (hx : ρ / 2 ≤ x) (hp0 : 0 < p)
    (hp1 : ρ ^ 2 / 2 ≤ p) (hp2 : p ≤ 2 * ρ ^ 2) (hα0 : 0 ≤ α) (hαA : α ≤ A)
    (hxyA : 2 * x * y ≤ A) (hd : |2 * x * y - α| ≤ 2 / ρ ^ 2)
    (hxp : |x ^ 2 - p| ≤ 4 * A ^ 2 / ρ ^ 2) (hA3 : 4 * A ^ 3 ≤ ρ ^ 2) :
    |y ^ 2 - α ^ 2 / (4 * p)| ≤ 18 * A / ρ ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hρ2' : 0 < ρ ^ 2 := by positivity
  have hA0 : 0 ≤ A := hα0.trans hαA
  have e : y ^ 2 - α ^ 2 / (4 * p) =
      ((2 * x * y - α) * (2 * x * y + α) * p + α ^ 2 * (p - x ^ 2)) / (4 * x ^ 2 * p) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * x ^ 2 * p),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have n1 : |(2 * x * y - α) * (2 * x * y + α) * p| ≤ 8 * A := by
    rw [abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (by positivity : 0 < 2 * x * y + α)]
    calc |2 * x * y - α| * (2 * x * y + α) * p ≤ 2 / ρ ^ 2 * (2 * A) * (2 * ρ ^ 2) := by
          gcongr; linarith
      _ = 8 * A := by field_simp; ring
  have n2 : |α ^ 2 * (p - x ^ 2)| ≤ A := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    calc α ^ 2 * |x ^ 2 - p| ≤ A ^ 2 * (4 * A ^ 2 / ρ ^ 2) := by gcongr
      _ = A * (4 * A ^ 3 / ρ ^ 2) := by ring
      _ ≤ A * 1 := by gcongr; rw [div_le_one hρ2']; exact hA3
      _ = A := mul_one A
  have hD : ρ ^ 4 / 2 ≤ 4 * x ^ 2 * p := by
    have : (ρ / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    have : (ρ / 2) ^ 2 * (ρ ^ 2 / 2) ≤ x ^ 2 * p := by gcongr
    nlinarith
  have := abs_add_le ((2 * x * y - α) * (2 * x * y + α) * p) (α ^ 2 * (p - x ^ 2))
  have h9 : |(2 * x * y - α) * (2 * x * y + α) * p + α ^ 2 * (p - x ^ 2)| ≤ 9 * A := by linarith
  calc |(2 * x * y - α) * (2 * x * y + α) * p + α ^ 2 * (p - x ^ 2)| * ρ ^ 4 ≤ 9 * A * ρ ^ 4 := by
        gcongr
    _ = 18 * A * (ρ ^ 4 / 2) := by ring
    _ ≤ 18 * A * (4 * x ^ 2 * p) := by gcongr

/-- **The refined `x²`**: `|x² − p − (α²/4 − α/π + 2/π²)/p| ≤ (K + 30A)/ρ⁴`. -/
theorem fres_x2 {x y ρ θ p a α K : ℝ} (hy : 0 < y) (hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2)
    (hρ : 64 ≤ ρ) (hA : 64 * (1 + a) ^ 3 ≤ ρ) (ha0 : 0 ≤ a)
    (hθ2 : |θ - y / ρ| ≤ θ ^ 3) (hθ0 : 0 < θ) (hθA : θ ≤ 2 * (1 + a) / ρ ^ 2)
    (hRe : |x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / π ^ 2 * (x ^ 2 - y ^ 2) / ρ ^ 4 +
      4 / π ^ 3 * (x * y) / ρ ^ 4| ≤ K / ρ ^ 4)
    (hx : ρ / 2 ≤ x) (hxρ : x ≤ ρ) (hI : |2 * x * y - a| ≤ 1 / ρ ^ 2) (hyA : y ≤ (1 + a) / ρ)
    (hρp : |ρ ^ 2 - p| ≤ 5 * (1 + a) ^ 2 / ρ ^ 2) (hxp : |x ^ 2 - p| ≤ 4 * (1 + a) ^ 2 / ρ ^ 2)
    (hp1 : ρ ^ 2 / 2 ≤ p) (hp2 : p ≤ 2 * ρ ^ 2) (hlog : |a - α| ≤ 7 * (1 + a) ^ 2 / ρ ^ 4)
    (hα0 : 0 ≤ α) (hαA : α ≤ 1 + a) :
    |x ^ 2 - p - (α ^ 2 / (4 * p) - α / (π * p) + 2 / (π ^ 2 * p))| ≤
      (K + 30 * (1 + a)) / ρ ^ 4 := by
  have hπ := Real.pi_gt_three
  have hρ0 : 0 < ρ := by linarith
  set A := 1 + a with hA_def
  have hA1 : 1 ≤ A := by linarith
  have hρ2' : 0 < ρ ^ 2 := by positivity
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hA2 : 64 * A ^ 2 ≤ ρ := by nlinarith only [hA, hA1]
  have hρρ : ρ ≤ ρ ^ 2 := by nlinarith only [hρ]
  have hA3 : 6 * A ^ 3 ≤ ρ ^ 2 := by nlinarith only [hA, hρρ, hA1]
  have s1 : |θ - y / ρ| ≤ 1 / ρ ^ 4 := hθ2.trans (fx_theta hρ hA hθ0 hθA)
  obtain ⟨i1, i2⟩ := abs_le.1 hI
  have hr1 : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one hρ2']; nlinarith only [hρ]
  have hxyA : 2 * x * y ≤ A := by linarith only [i2, hr1, hA_def]
  have hy21 : y ^ 2 ≤ 1 := by
    have : y ^ 2 ≤ (A / ρ) ^ 2 := pow_le_pow_left₀ hy.le hyA 2
    refine this.trans ?_
    rw [div_pow, div_le_one hρ2']; nlinarith only [hA2, hρρ, hA1]
  have s2 := fx_rem hy hx0 hρ2 hρ0 hy21 hxyA hRe
  have s3 := fx_inv hρ0 hp0 hp1 hA2 hρρ hρp
  have h7 : 7 * A ^ 2 / ρ ^ 4 ≤ 1 / ρ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hρ2']
    nlinarith only [hA2, hρρ, hA1, hρ2', hρ]
  have hd : |2 * x * y - α| ≤ 2 / ρ ^ 2 := by
    have h := abs_sub_le (2 * x * y) a α
    have e : 2 / ρ ^ 2 = 1 / ρ ^ 2 + 1 / ρ ^ 2 := by ring
    linarith only [h, hI, hlog, h7, e]
  have hpxρ : |p - x * ρ| ≤ 6 * A ^ 2 / ρ ^ 2 := by
    have h1 : 0 ≤ ρ ^ 2 - x * ρ := by
      have := mul_nonneg hρ0.le (sub_nonneg.2 hxρ)
      linarith only [this]
    have h2 : ρ ^ 2 - x * ρ ≤ y ^ 2 := by
      have := mul_nonneg hx0.le (sub_nonneg.2 hxρ)
      nlinarith only [this, hρ2]
    have hy2 : y ^ 2 ≤ A ^ 2 / ρ ^ 2 := by
      have : y ^ 2 ≤ (A / ρ) ^ 2 := pow_le_pow_left₀ hy.le hyA 2
      rwa [div_pow] at this
    have e : p - x * ρ = (p - ρ ^ 2) + (ρ ^ 2 - x * ρ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm, abs_of_nonneg h1]
    have e6 : 6 * A ^ 2 / ρ ^ 2 = 5 * A ^ 2 / ρ ^ 2 + A ^ 2 / ρ ^ 2 := by ring
    linarith only [e6, hρp, h2, hy2]
  have s4 := fx_s4 hρ0 hx hp0 hp1 hp2 hα0 hαA hd hpxρ hA3
  have hA0 : (0 : ℝ) ≤ A ^ 3 := pow_nonneg (by linarith only [hA1]) 3
  have s5 := fx_s5 hy hρ0 hx hp0 hp1 hp2 hα0 hαA hxyA hd hxp (by linarith only [hA3, hA0])
  have e : x ^ 2 - p - (α ^ 2 / (4 * p) - α / (π * p) + 2 / (π ^ 2 * p)) =
      (y ^ 2 - α ^ 2 / (4 * p)) - 2 / π * ((θ - y / ρ) + (y / ρ - α / (2 * p))) +
        2 / π ^ 2 * (1 / ρ ^ 2 - 1 / p) +
        (x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / (π ^ 2 * ρ ^ 2)) := by
    field_simp; ring
  rw [e]
  have c1 : 2 / π ≤ 2 / 3 := by gcongr
  have c2 : 2 / π ^ 2 ≤ 2 / 9 := by gcongr; nlinarith only [hπ]
  have t2 : |2 / π * ((θ - y / ρ) + (y / ρ - α / (2 * p)))| ≤ 2 / 3 * (11 / ρ ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have : |(θ - y / ρ) + (y / ρ - α / (2 * p))| ≤ 11 / ρ ^ 4 := by
      have := abs_add_le (θ - y / ρ) (y / ρ - α / (2 * p))
      have e : 11 / ρ ^ 4 = 1 / ρ ^ 4 + 10 / ρ ^ 4 := by ring
      linarith
    gcongr
  have t3 : |2 / π ^ 2 * (1 / ρ ^ 2 - 1 / p)| ≤ 2 / 9 * (1 / ρ ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]; gcongr
  set u1 := y ^ 2 - α ^ 2 / (4 * p)
  set u2 := 2 / π * ((θ - y / ρ) + (y / ρ - α / (2 * p)))
  set u3 := 2 / π ^ 2 * (1 / ρ ^ 2 - 1 / p)
  set u4 := x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / (π ^ 2 * ρ ^ 2)
  have a1 := abs_add_le (u1 - u2 + u3) u4
  have a2 := abs_add_le (u1 - u2) u3
  have a3 := abs_sub u1 u2
  have hr : 0 < 1 / ρ ^ 4 := by positivity
  have e1 : (K + 30 * A) / ρ ^ 4 = K / ρ ^ 4 + 30 * A * (1 / ρ ^ 4) := by ring
  have e2 : (K + 1 + A) / ρ ^ 4 = K / ρ ^ 4 + (1 + A) * (1 / ρ ^ 4) := by ring
  have e3 : 18 * A / ρ ^ 4 = 18 * A * (1 / ρ ^ 4) := by ring
  rw [e2] at s2
  rw [e3] at s5
  rw [e1]
  have hAr : 1 / ρ ^ 4 ≤ A * (1 / ρ ^ 4) := le_mul_of_one_le_left hr.le hA1
  have e4 : 2 / 3 * (11 / ρ ^ 4) = 22 / 3 * (1 / ρ ^ 4) := by ring
  rw [e4] at t2
  linarith only [a1, a2, a3, s2, s5, t2, t3, hAr, hr]

/-- From `x²` to `x`, and `y = 2xy/(2x)`, in terms of `λ = √p`, `μ = 1 + α`. -/
theorem fres_xy {x y ρ p a α K : ℝ} (hρ : 64 ≤ ρ) (hx : ρ / 2 ≤ x) (hK0 : 0 ≤ K)
    (hI : |2 * x * y - a| ≤ 1 / ρ ^ 2) (hxp : |x ^ 2 - p| ≤ 4 * (1 + a) ^ 2 / ρ ^ 2)
    (hρp : |ρ ^ 2 - p| ≤ 1 / ρ) (hp1 : ρ ^ 2 / 2 ≤ p) (hp2 : p ≤ 2 * ρ ^ 2)
    (hlog : |a - α| ≤ 7 * (1 + a) ^ 2 / ρ ^ 4) (hα0 : 0 ≤ α) (hαA : α ≤ 1 + a)
    (hAμ : 1 + a ≤ 2 * (1 + α)) (hA : 64 * (1 + a) ^ 3 ≤ ρ) (ha0 : 0 ≤ a)
    (hx2 : |x ^ 2 - p - (α ^ 2 / (4 * p) - α / (π * p) + 2 / (π ^ 2 * p))| ≤
      (K + 30 * (1 + a)) / ρ ^ 4) :
    |x - (√p + (α ^ 2 - 4 * α / π + 8 / π ^ 2) / (8 * √p ^ 3))| ≤
        (8 * K + 300) * (1 + α) / √p ^ 5 ∧
      |y - α / (2 * √p)| ≤ 80 / √p ^ 3 := by
  have hπ := Real.pi_gt_three
  have hρ0 : 0 < ρ := by linarith
  have hρ2' : 0 < ρ ^ 2 := by positivity
  have hp0 : 0 < p := by linarith
  set A := 1 + a with hA_def
  have hA1 : 1 ≤ A := by linarith
  set μ := 1 + α with hμ_def
  have hμ1 : 1 ≤ μ := by linarith
  set l := √p with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 hp0
  have hl2 : l ^ 2 = p := Real.sq_sqrt hp0.le
  have hx0 : 0 < x := by linarith
  -- `ρ` versus `λ`
  have hρl2 : l ^ 2 ≤ 2 * ρ ^ 2 := by rw [hl2]; exact hp2
  have hρl : l ≤ 2 * ρ := by nlinarith only [hρl2, hρ0, hl0]
  have hlρ : ρ ≤ 2 * l := by
    obtain ⟨-, q2⟩ := abs_le.1 hρp
    have : 1 / ρ ≤ 1 := by rw [div_le_one hρ0]; linarith only [hρ]
    nlinarith only [q2, this, hl2, hl0, hρ0, hρ]
  have i4 : 1 / ρ ^ 4 ≤ 4 / l ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hρl2, hl0, hρ0]
  have i2 : 1 / ρ ^ 2 ≤ 2 / l ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hρl2]
  have hA3 : 64 * A ^ 3 ≤ ρ := hA
  have hA2 : 64 * A ^ 2 ≤ ρ := by nlinarith only [hA, hA1]
  have hμ3 : μ ^ 3 ≤ l ^ 2 := by
    have : μ ≤ 2 * A := by linarith only [hαA, hA_def, hμ_def, hA1]
    have h1 : μ ^ 3 ≤ (2 * A) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
    have hl1 : 1 ≤ l := by nlinarith only [hl2, hp1, hρ, hl0]
    nlinarith only [h1, hA3, hlρ, hl1, hl0]
  -- `|x − λ|`
  have hxl : |x - l| ≤ 32 * μ ^ 2 / l ^ 3 := by
    have e : x - l = (x ^ 2 - p) / (x + l) := by rw [← hl2]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < x + l), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h1 : |x ^ 2 - p| ≤ 32 * μ ^ 2 / l ^ 2 := by
      refine hxp.trans ?_
      have : A ^ 2 ≤ 4 * μ ^ 2 := by nlinarith only [hAμ, hA1]
      calc 4 * A ^ 2 / ρ ^ 2 = 4 * A ^ 2 * (1 / ρ ^ 2) := by ring
        _ ≤ 4 * (4 * μ ^ 2) * (2 / l ^ 2) := by gcongr
        _ = 32 * μ ^ 2 / l ^ 2 := by ring
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, abs_nonneg (x ^ 2 - p), hx0, hl0, pow_pos hl0 2]
  have hc : |α ^ 2 - 4 * α / π + 8 / π ^ 2| ≤ 4 * μ ^ 2 := by
    have : 4 * α / π ≤ 4 * α := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hα0, hπ]
    have : 8 / π ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hπ]
    rw [abs_le]; constructor <;> nlinarith only [hα0, this, hμ_def, ‹4 * α / π ≤ 4 * α›,
      (by positivity : (0 : ℝ) ≤ 4 * α / π), (by positivity : (0 : ℝ) ≤ 8 / π ^ 2)]
  constructor
  · set c := α ^ 2 - 4 * α / π + 8 / π ^ 2 with hc_def
    set e := x ^ 2 - p - (α ^ 2 / (4 * p) - α / (π * p) + 2 / (π ^ 2 * p)) with he_def
    have hT : α ^ 2 / (4 * p) - α / (π * p) + 2 / (π ^ 2 * p) = c / (4 * l ^ 2) := by
      rw [hc_def, ← hl2]; field_simp; ring
    have hx2' : x ^ 2 = l ^ 2 + c / (4 * l ^ 2) + e := by rw [he_def, hT, ← hl2]; ring
    have key : x - (l + c / (8 * l ^ 3)) =
        e / (x + l) + c * (l - x) / (8 * l ^ 3 * (x + l)) := by
      rw [show e = x ^ 2 - l ^ 2 - c / (4 * l ^ 2) by linarith only [hx2']]
      field_simp; ring
    rw [key]
    have he : |e| ≤ (4 * K + 240) * μ / l ^ 4 := by
      refine hx2.trans ?_
      calc (K + 30 * A) / ρ ^ 4 = (K + 30 * A) * (1 / ρ ^ 4) := by ring
        _ ≤ (K + 30 * (2 * μ)) * (4 / l ^ 4) := by gcongr
        _ = (4 * K + 240 * μ) / l ^ 4 := by ring
        _ ≤ (4 * K + 240) * μ / l ^ 4 := by
            gcongr; nlinarith only [hK0, hμ1]
    have t1 : |e / (x + l)| ≤ (4 * K + 240) * μ / l ^ 5 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < x + l)]
      calc |e| / (x + l) ≤ |e| / l := div_le_div_of_nonneg_left (abs_nonneg _) hl0 (by linarith)
        _ ≤ (4 * K + 240) * μ / l ^ 4 / l := by gcongr
        _ = (4 * K + 240) * μ / l ^ 5 := by ring
    have t2 : |c * (l - x) / (8 * l ^ 3 * (x + l))| ≤ 16 * μ / l ^ 5 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 8 * l ^ 3 * (x + l)), abs_sub_comm]
      have hnum : |c| * |x - l| ≤ 4 * μ ^ 2 * (32 * μ ^ 2 / l ^ 3) :=
        mul_le_mul hc hxl (abs_nonneg _) (by positivity)
      have hden : 8 * l ^ 4 ≤ 8 * l ^ 3 * (x + l) := by
        have : 0 < l ^ 3 := by positivity
        nlinarith only [this, hx0]
      calc |c| * |x - l| / (8 * l ^ 3 * (x + l)) ≤
          4 * μ ^ 2 * (32 * μ ^ 2 / l ^ 3) / (8 * l ^ 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 16 * μ * μ ^ 3 / l ^ 7 := by field_simp; ring
        _ ≤ 16 * μ * l ^ 2 / l ^ 7 := by gcongr
        _ = 16 * μ / l ^ 5 := by field_simp
    have := abs_add_le (e / (x + l)) (c * (l - x) / (8 * l ^ 3 * (x + l)))
    have e3 : (4 * K + 240) * μ / l ^ 5 + 16 * μ / l ^ 5 = (4 * K + 256) * μ / l ^ 5 := by ring
    have e4 : (4 * K + 256) * μ / l ^ 5 ≤ (8 * K + 300) * μ / l ^ 5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK0])
        (by linarith only [hμ1])) (by positivity)
    linarith only [this, t1, t2, e3, e4]
  · have key2 : y - α / (2 * l) = ((2 * x * y - α) * l - α * (x - l)) / (2 * x * l) := by
      field_simp; ring
    rw [key2, abs_div, abs_of_pos (by positivity : 0 < 2 * x * l)]
    have h7 : 7 * A ^ 2 / ρ ^ 4 ≤ 1 / ρ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hρ2']
      have : ρ ≤ ρ ^ 2 := by nlinarith only [hρ]
      nlinarith only [hA2, this, hρ2', hA1]
    have hd : |2 * x * y - α| ≤ 4 / l ^ 2 := by
      have h := abs_sub_le (2 * x * y) a α
      have e : 4 / l ^ 2 = 2 * (2 / l ^ 2) := by ring
      linarith only [h, hI, hlog, h7, i2, e]
    have n1 : |(2 * x * y - α) * l| ≤ 4 / l := by
      rw [abs_mul, abs_of_pos hl0]
      calc |2 * x * y - α| * l ≤ 4 / l ^ 2 * l := by gcongr
        _ = 4 / l := by field_simp
    have n2 : |α * (x - l)| ≤ 32 / l := by
      rw [abs_mul, abs_of_nonneg hα0]
      have hαμ : α ≤ μ := by linarith only [hμ_def]
      calc α * |x - l| ≤ μ * (32 * μ ^ 2 / l ^ 3) := by gcongr
        _ = 32 * μ ^ 3 / l ^ 3 := by ring
        _ ≤ 32 * l ^ 2 / l ^ 3 := by gcongr
        _ = 32 / l := by field_simp
    have hden : l ^ 2 / 2 ≤ 2 * x * l := by nlinarith only [hx, hρl, hl0]
    have hnum := abs_sub ((2 * x * y - α) * l) (α * (x - l))
    have e36 : 36 / l = 4 / l + 32 / l := by ring
    calc |(2 * x * y - α) * l - α * (x - l)| / (2 * x * l) ≤ (36 / l) / (l ^ 2 / 2) :=
          div_le_div₀ (by positivity) (by linarith only [hnum, n1, n2, e36]) (by positivity) hden
      _ = 72 / l ^ 3 := by field_simp; ring
      _ ≤ 80 / l ^ 3 := by gcongr; norm_num

/-- **The real step.** -/
theorem fres_real {x y ρ θ p K : ℝ} (hy : 0 < y) (hxy : y < x) (hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2 * (y / ρ)) (hθ2 : |θ - y / ρ| ≤ θ ^ 3)
    (hρ : 64 ≤ ρ) (hK0 : 0 ≤ K) (hK : K ≤ ρ) (ha0 : 0 ≤ fresAlpha ρ)
    (hA : 64 * (1 + fresAlpha ρ) ^ 3 ≤ ρ)
    (hIm : |2 * x * y - fresAlpha ρ + 2 / π ^ 3 * (x ^ 2 - y ^ 2) / ρ ^ 4 +
      4 / π ^ 2 * (x * y) / ρ ^ 4| ≤ K / ρ ^ 4)
    (hRe : |x ^ 2 - y ^ 2 - p + 2 / π * θ - 2 / π ^ 2 * (x ^ 2 - y ^ 2) / ρ ^ 4 +
      4 / π ^ 3 * (x * y) / ρ ^ 4| ≤ K / ρ ^ 4) :
    0 < p ∧ |ρ ^ 2 - p| ≤ 1 / 4 ∧ |x ^ 2 - p| ≤ 1 / 4 ∧
      |x - (√p + (fresAlpha √p ^ 2 - 4 * fresAlpha √p / π + 8 / π ^ 2) / (8 * √p ^ 3))| ≤
        (8 * K + 300) * (1 + fresAlpha √p) / √p ^ 5 ∧
      |y - fresAlpha √p / (2 * √p)| ≤ 80 / √p ^ 3 := by
  obtain ⟨hx, hxρ, hI, hyA, hθA, hρp, hxp⟩ :=
    fres_crude hy hxy hρ2 hθ0 hθ1 ha0 hρ hK hIm hRe
  obtain ⟨hρp', hxp', hp1, hp2, hlog, hα0, hαA, hAμ⟩ := fres_lam rfl ha0 hρ hA hρp hxp
  have hx2 := fres_x2 hy hρ2 hρ hA ha0 hθ2 hθ0 hθA hRe hx hxρ hI hyA hρp hxp hp1 hp2 hlog hα0
    hαA
  obtain ⟨h1, h2⟩ := fres_xy hρ hx hK0 hI hxp hρp' hp1 hp2 hlog hα0 hαA hAμ hA ha0 hx2
  have hr : 1 / ρ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hρ0 : 0 < ρ ^ 2 := by positivity
  exact ⟨by linarith, hρp'.trans hr, hxp'.trans hr, h1, h2⟩

theorem fresAlpha_eventually : ∃ R : ℝ, ∀ ρ, R ≤ ρ → 0 ≤ fresAlpha ρ ∧
    64 * (1 + fresAlpha ρ) ^ 3 ≤ ρ := by
  have hπ := Real.pi_gt_three
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h1 : ∀ᶠ t in atTop, Real.log t ^ 3 / (1 * t + 0) < 1 / (512 * π) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 3))
  refine ⟨max (X₀ / π) 1, fun ρ hρ => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρX : X₀ ≤ π * ρ := by
    have := (le_max_left _ _).trans hρ
    rw [div_le_iff₀ (by linarith)] at this; linarith
  obtain ⟨ha, hb⟩ := hX₀ (π * ρ) hρX
  have hL : 1 ≤ Real.log (π * ρ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have hα : fresAlpha ρ ≤ Real.log (π * ρ) := by
    unfold fresAlpha
    have : 2 / π ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hα0 : 0 ≤ fresAlpha ρ := by unfold fresAlpha; positivity
  refine ⟨hα0, ?_⟩
  have h3 : (1 + fresAlpha ρ) ^ 3 ≤ (2 * Real.log (π * ρ)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  rw [one_mul, add_zero, div_lt_div_iff₀ (by positivity) (by positivity)] at ha
  nlinarith

/-- `D = z² − p − iα + (2/π)θ − q/z²` in real and imaginary parts. -/
theorem fres_D_re_im (z : ℂ) (p a θ : ℝ) :
    (z ^ 2 - (p : ℂ) - (a : ℂ) * I + ((2 / π * θ : ℝ) : ℂ) -
        (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2).re =
      z.re ^ 2 - z.im ^ 2 - p + 2 / π * θ - 2 / π ^ 2 * (z.re ^ 2 - z.im ^ 2) / ‖z‖ ^ 4 +
        4 / π ^ 3 * (z.re * z.im) / ‖z‖ ^ 4 ∧
    (z ^ 2 - (p : ℂ) - (a : ℂ) * I + ((2 / π * θ : ℝ) : ℂ) -
        (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2).im =
      2 * z.re * z.im - a + 2 / π ^ 3 * (z.re ^ 2 - z.im ^ 2) / ‖z‖ ^ 4 +
        4 / π ^ 2 * (z.re * z.im) / ‖z‖ ^ 4 := by
  have hn : Complex.normSq (z ^ 2) = ‖z‖ ^ 4 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow]; ring
  have h2re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, mul_re]; ring
  have h2im : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, mul_im]; ring
  constructor
  · simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, Complex.div_re, hn,
      h2re, h2im, sub_im, mul_im]
    ring
  · simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, Complex.div_im, hn,
      h2re, h2im, sub_re, mul_re]
    ring

/-- **From the localization to `x, y`.** -/
theorem fres_from_loc {K : ℝ} (hK0 : 0 ≤ K) : ∃ R : ℝ, ∀ z : ℂ, ∀ p : ℝ, 0 < z.im →
    z.im < z.re → R ≤ ‖z‖ →
    ‖z ^ 2 - (p : ℂ) - (fresAlpha ‖z‖ : ℂ) * I + ((2 / π * arg z : ℝ) : ℂ) -
      (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2‖ ≤ K / ‖z‖ ^ 4 →
    0 < p ∧ |‖z‖ ^ 2 - p| ≤ 1 / 4 ∧ |z.re ^ 2 - p| ≤ 1 / 4 ∧
      |z.re - (√p + (fresAlpha √p ^ 2 - 4 * fresAlpha √p / π + 8 / π ^ 2) / (8 * √p ^ 3))| ≤
        (8 * K + 300) * (1 + fresAlpha √p) / √p ^ 5 ∧
      |z.im - fresAlpha √p / (2 * √p)| ≤ 80 / √p ^ 3 := by
  obtain ⟨R₀, hR₀⟩ := fresAlpha_eventually
  refine ⟨max (max 64 K) R₀, fun z p hy hxy hR hD => ?_⟩
  have h64 : 64 ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hK : K ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  obtain ⟨ha0, hA⟩ := hR₀ ‖z‖ ((le_max_right _ _).trans hR)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hre : 0 < z.re := by linarith
  have hρ2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hθ0 : 0 < arg z := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hy.le) fun h => ?_
    exact hy.ne' (arg_eq_zero_iff.1 h.symm).2
  have hθ1 : arg z ≤ π / 2 * (z.im / ‖z‖) := by
    have := abs_arg_le_of_re_pos hre
    rwa [abs_of_pos hθ0, abs_of_pos hy] at this
  have hθ2 : |arg z - z.im / ‖z‖| ≤ arg z ^ 3 := by
    rw [← sin_arg]
    have h1 := Real.sin_le hθ0.le
    have h2 := Real.sin_gt_sub_cube hθ0
    rw [abs_of_nonneg (by linarith)]
    have : 0 < arg z ^ 3 := by positivity
    linarith
  obtain ⟨eRe, eIm⟩ := fres_D_re_im z p (fresAlpha ‖z‖) (arg z)
  have hRe := (abs_re_le_norm _).trans hD
  have hIm := (abs_im_le_norm _).trans hD
  rw [eRe] at hRe
  rw [eIm] at hIm
  exact fres_real hy hxy hρ2 hθ0 hθ1 hθ2 h64 hK0 hK ha0 hA hIm hRe

end Azurite.DLMF
