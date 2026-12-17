/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8PhaseGen
public import Azurite.Texts.DLMF.Chapter9.Section7Neg

@[expose] public section

/-!
# DLMF 9.8.22, 9.8.23: the phases

  `θ(x) ∼ π/4 + ⅔(−x)^{3/2}(1 + (5/32)x^{−3} + (1105/6144)x^{−6} + (82825/65536)x^{−9}
            + (1282031525/58720256)x^{−12} + ⋯)`,
  `ϕ(x) ∼ −π/4 + ⅔(−x)^{3/2}(1 − (7/32)x^{−3} − (1463/6144)x^{−6} − (495271/327680)x^{−9}
            − (206530429/8388608)x^{−12} − ⋯)`,

as `x → −∞`, with the five listed terms and an `O((−x)^{−27/2})` remainder (`dlmf_9_8_22`,
`dlmf_9_8_23`).

`airy_phase_expansion` gives the expansion with an unknown constant `L`. The constant:
by 9.7.9, 9.7.11 (resp. 9.7.10, 9.7.12) on the positive real axis,
`(Ai(−y), Bi(−y)) ≈ π^{−1/2}y^{−1/4}(cos(ζ − π/4), −sin(ζ − π/4))`, so
`cos(θ − ζ − π/4) → 1` and `L ≡ π/4 (mod 2π)`; explicit bounds on `θ − ζ` from 9.8.20 put `L`
in `[π/6, π/6 + 2]`.

DLMF's statement that each remainder is bounded by the first neglected term (Nemes 2021) is not
formalized.
-/

open Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The §9.7 expansions on the positive real axis -/

theorem ofReal_mem_sector {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ∈ closedSectorDLMF 0 (2 * π / 3 - π / 3) := by
  refine ⟨by exact_mod_cast hy.ne', ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [Complex.arg_ofReal_of_nonneg hy.le, abs_zero]
  linarith [Real.pi_pos]

theorem airy_neg_ofReal (y : ℝ) : -(y : ℂ) = ((-y : ℝ) : ℂ) := by push_cast; rfl

theorem cpow_quarter_ofReal {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (1 / 4 : ℂ) = ((y ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hy.le]; push_cast; rfl

/-- 9.7.9 with `n = 1` on `z = y > 0`. -/
theorem airyAi_neg_real_approx {y : ℝ} (hy : 0 < y) :
    |Real.sqrt π * y ^ (1 / 4 : ℝ) * Airy.Ai (-y) - (Real.cos (airyXi y - π / 4) +
      Real.sin (airyXi y - π / 4) * (airyU 1 / airyXi y))| ≤
      airyU 2 / (airyXi y ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) := by
  have h := dlmf_9_7_9 (δ := π / 3) (by positivity) (by linarith [Real.pi_pos]) 1
    (ofReal_mem_sector hy)
  rw [airyZeta_ofReal hy, cpow_quarter_ofReal hy, airy_neg_ofReal, airyAi_ofReal,
    show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six] at h
  simp only [range_one, sum_singleton, pow_zero, one_mul, div_one, Complex.ofReal_im, abs_zero,
    Real.exp_zero, mul_zero, zero_add, pow_one, Complex.norm_real] at h
  rw [show (3 * (2 * 1) : ℕ) = 6 by norm_num, show (2 * 1 : ℕ) = 2 by norm_num, airyU] at h
  have e : (Real.sqrt π : ℂ) * ((y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Airy.Ai (-y) : ℂ) -
      (Complex.cos ((airyXi y : ℂ) - π / 4) * ((1 : ℝ) : ℂ) +
        Complex.sin ((airyXi y : ℂ) - π / 4) * ((airyU 1 : ℂ) / (airyXi y : ℂ))) =
      ((Real.sqrt π * y ^ (1 / 4 : ℝ) * Airy.Ai (-y) - (Real.cos (airyXi y - π / 4) +
        Real.sin (airyXi y - π / 4) * (airyU 1 / airyXi y)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- 9.7.11 with `n = 1` on `z = y > 0`. -/
theorem airyBi_neg_real_approx {y : ℝ} (hy : 0 < y) :
    |Real.sqrt π * y ^ (1 / 4 : ℝ) * Airy.Bi (-y) - (-Real.sin (airyXi y - π / 4) +
      Real.cos (airyXi y - π / 4) * (airyU 1 / airyXi y))| ≤
      airyU 2 / (airyXi y ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) := by
  have h := dlmf_9_7_11 (δ := π / 3) (by positivity) (by linarith [Real.pi_pos]) 1
    (ofReal_mem_sector hy)
  rw [airyZeta_ofReal hy, cpow_quarter_ofReal hy, airy_neg_ofReal, airyBi_ofReal,
    show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six] at h
  simp only [range_one, sum_singleton, pow_zero, one_mul, div_one, Complex.ofReal_im, abs_zero,
    Real.exp_zero, mul_zero, zero_add, pow_one, Complex.norm_real] at h
  rw [show (3 * (2 * 1) : ℕ) = 6 by norm_num, show (2 * 1 : ℕ) = 2 by norm_num, airyU] at h
  have e : (Real.sqrt π : ℂ) * ((y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Airy.Bi (-y) : ℂ) -
      (-Complex.sin ((airyXi y : ℂ) - π / 4) * ((1 : ℝ) : ℂ) +
        Complex.cos ((airyXi y : ℂ) - π / 4) * ((airyU 1 : ℂ) / (airyXi y : ℂ))) =
      ((Real.sqrt π * y ^ (1 / 4 : ℝ) * Airy.Bi (-y) - (-Real.sin (airyXi y - π / 4) +
        Real.cos (airyXi y - π / 4) * (airyU 1 / airyXi y)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- 9.7.10 with `n = 0` on `z = y > 0`. -/
theorem airyAiD_neg_real_approx {y : ℝ} (hy : 0 < y) :
    |Real.sqrt π / y ^ (1 / 4 : ℝ) * Airy.AiD (-y) - (Real.sin (airyXi y - π / 4) -
      Real.cos (airyXi y - π / 4) * (airyV 1 / airyXi y))| ≤
      (airyU 2 + 7 / 6 * airyU 1) / (airyXi y ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) := by
  have h := dlmf_9_7_10 (δ := π / 3) (by positivity) (by linarith [Real.pi_pos]) 0
    (ofReal_mem_sector hy)
  rw [airyZeta_ofReal hy, cpow_quarter_ofReal hy, airy_neg_ofReal, airyAiD_ofReal,
    show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six] at h
  simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, div_one, Complex.ofReal_im,
    abs_zero, Real.exp_zero, mul_zero, pow_one, Complex.norm_real, airyV_zero] at h
  norm_num at h
  have e : (Real.sqrt π : ℂ) / ((y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Airy.AiD (-y) : ℂ) -
      (Complex.sin ((airyXi y : ℂ) - π / 4) -
        Complex.cos ((airyXi y : ℂ) - π / 4) * ((airyV 1 : ℂ) / (airyXi y : ℂ))) =
      ((Real.sqrt π / y ^ (1 / 4 : ℝ) * Airy.AiD (-y) - (Real.sin (airyXi y - π / 4) -
        Real.cos (airyXi y - π / 4) * (airyV 1 / airyXi y)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [show Real.sqrt (1 / 2) = (Real.sqrt 2)⁻¹ by rw [one_div, Real.sqrt_inv]]
  norm_num

/-- 9.7.12 with `n = 0` on `z = y > 0`. -/
theorem airyBiD_neg_real_approx {y : ℝ} (hy : 0 < y) :
    |Real.sqrt π / y ^ (1 / 4 : ℝ) * Airy.BiD (-y) - (Real.cos (airyXi y - π / 4) +
      Real.sin (airyXi y - π / 4) * (airyV 1 / airyXi y))| ≤
      (airyU 2 + 7 / 6 * airyU 1) / (airyXi y ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) := by
  have h := dlmf_9_7_12 (δ := π / 3) (by positivity) (by linarith [Real.pi_pos]) 0
    (ofReal_mem_sector hy)
  rw [airyZeta_ofReal hy, cpow_quarter_ofReal hy, airy_neg_ofReal, airyBiD_ofReal,
    show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six] at h
  simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, div_one, Complex.ofReal_im,
    abs_zero, Real.exp_zero, mul_zero, pow_one, Complex.norm_real, airyV_zero] at h
  norm_num at h
  have e : (Real.sqrt π : ℂ) / ((y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Airy.BiD (-y) : ℂ) -
      (Complex.cos ((airyXi y : ℂ) - π / 4) +
        Complex.sin ((airyXi y : ℂ) - π / 4) * ((airyV 1 : ℂ) / (airyXi y : ℂ))) =
      ((Real.sqrt π / y ^ (1 / 4 : ℝ) * Airy.BiD (-y) - (Real.cos (airyXi y - π / 4) +
        Real.sin (airyXi y - π / 4) * (airyV 1 / airyXi y)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [show Real.sqrt (1 / 2) = (Real.sqrt 2)⁻¹ by rw [one_div, Real.sqrt_inv]]
  norm_num

/-! ### Pinning the constant -/

/-- If `(A, B) = √W (sin t, cos t)` is within `e` of `(sin β, cos β)` and `W` is within `e′` of
`1`, then `cos(t − β)` is within `2(2e + e′)` of `1`. -/
theorem cos_sub_near_one {W t β A B e e' : ℝ} (hW : 1 / 4 ≤ W) (hWe : |W - 1| ≤ e')
    (hA : A = Real.sqrt W * Real.sin t) (hB : B = Real.sqrt W * Real.cos t)
    (h1 : |A - Real.sin β| ≤ e) (h2 : |B - Real.cos β| ≤ e) :
    |Real.cos (t - β) - 1| ≤ 2 * (2 * e + e') := by
  set r := Real.sqrt W with hr
  have hr2 : r ^ 2 = W := Real.sq_sqrt (by linarith)
  have hr0 : 1 / 2 ≤ r := by
    rw [hr, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hW
  have hrc : r * Real.cos (t - β) - 1 = (B - Real.cos β) * Real.cos β + (A - Real.sin β) * Real.sin β := by
    rw [hA, hB, Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq β]
  have hb1 : |r * Real.cos (t - β) - 1| ≤ 2 * e := by
    rw [hrc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h2 (Real.abs_cos_le_one β) (abs_nonneg _) ((abs_nonneg _).trans h2)
    have := mul_le_mul h1 (Real.abs_sin_le_one β) (abs_nonneg _) ((abs_nonneg _).trans h1)
    linarith
  have hb2 : |1 - r| ≤ e' := by
    have h : |1 - r| * (1 + r) = |W - 1| := by
      rw [← hr2, show r ^ 2 - 1 = -((1 - r) * (1 + r)) by ring, abs_neg, abs_mul,
        abs_of_pos (by linarith : 0 < 1 + r)]
    have : |1 - r| ≤ |1 - r| * (1 + r) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith
  have e1 : Real.cos (t - β) - 1 = ((r * Real.cos (t - β) - 1) + (1 - r)) / r := by
    field_simp; ring
  rw [e1, abs_div, abs_of_pos (by linarith : 0 < r), div_le_iff₀ (by linarith)]
  have := (abs_add_le (r * Real.cos (t - β) - 1) (1 - r))
  have h0 : 0 ≤ 2 * e + e' := by linarith [abs_nonneg (1 - r), abs_nonneg (r * Real.cos (t - β) - 1)]
  nlinarith

/-- A constant `≡ c (mod 2π)` lying with `c` in an interval shorter than `2π` is `c`. -/
theorem eq_of_cos_sub_eq_one {L c lo hi : ℝ} (h : Real.cos (L - c) = 1) (hL : L ∈ Icc lo hi)
    (hc : c ∈ Icc lo hi) (hlen : hi - lo < 2 * π) : L = c := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (L - c)).1 h
  have hk1 : |(k : ℝ) * (2 * π)| < 2 * π := by
    rw [hk, abs_lt]; constructor <;> linarith [hL.1, hL.2, hc.1, hc.2]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hk1
  have : |(k : ℝ)| < 1 := by
    by_contra hc'; push Not at hc'
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    rw [← Int.cast_abs] at this
    have : |k| < 1 := by exact_mod_cast this
    have := abs_lt.1 this
    omega
  rw [hk0] at hk; simp at hk; linarith

theorem tendsto_airyXi : Tendsto airyXi atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop (by norm_num)

/-- The error of the approximations, `→ 0`. -/
theorem tendsto_airy_err (K1 K2 : ℝ) :
    Tendsto (fun y => K1 / airyXi y + K2 / airyXi y ^ 2) atTop (𝓝 0) := by
  have h1 := tendsto_airyXi.inv_tendsto_atTop
  have := (h1.const_mul K1).add ((h1.pow 2).const_mul K2)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  refine this.congr fun y => ?_
  simp only [Pi.inv_apply]
  ring

/-! ### `θ` -/

theorem airyMCoeff_vals : airyMCoeff 0 = 1 ∧ airyMCoeff 1 = 5 / 32 ∧ airyMCoeff 2 = 1155 / 2048 ∧
    airyMCoeff 3 = 425425 / 65536 ∧ airyMCoeff 4 = 1301375075 / 8388608 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [airyMCoeff, Nat.doubleFactorial, Nat.factorial]

/-- `W = π|x|^{1/2}M²` lies in `[1 − (5/32)|x|^{−3}, 1]` (9.8.20, `n = 1`). -/
theorem airyW_theta_bounds {x : ℝ} (hx : x < 0) :
    1 - 5 / 32 * (1 / (-x) ^ 3) ≤ π * Real.sqrt (-x) * airyM x ^ 2 ∧
      π * Real.sqrt (-x) * airyM x ^ 2 ≤ 1 := by
  have h := dlmf_9_8_20 hx 1
  obtain ⟨h0, h1, -, -, -⟩ := airyMCoeff_vals
  simp only [range_one, sum_singleton, h0, mul_zero, pow_zero, div_one, pow_one, mul_one] at h
  rw [h1] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hp := Real.pi_pos
  have hy3 : 0 < (-x) ^ 3 := pow_pos (by linarith) 3
  obtain ⟨ha, hb⟩ := h
  constructor
  · have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ π * Real.sqrt (-x))
    field_simp at this ⊢
    nlinarith
  · have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ π * Real.sqrt (-x))
    field_simp at this ⊢
    nlinarith

/-- `W = π|x|^{1/2}M² = 1 − a₁u + a₂u² − a₃u³ + a₄u⁴ + O(u⁵)` (9.8.20, `n = 5`). -/
theorem airyW_theta_approx {x : ℝ} (hx : x ≤ -1) :
    |π * Real.sqrt (-x) * airyM x ^ 2 - (1 + -5 / 32 * (1 / (-x) ^ 3) +
      1155 / 2048 * (1 / (-x) ^ 3) ^ 2 + -425425 / 65536 * (1 / (-x) ^ 3) ^ 3 +
      1301375075 / 8388608 * (1 / (-x) ^ 3) ^ 4)| ≤ airyMCoeff 5 * (1 / (-x) ^ 3) ^ 5 := by
  have hx0 : x < 0 := by linarith
  have hx' : x ≠ 0 := hx0.ne
  have h := dlmf_9_8_20 hx0 5
  obtain ⟨h0, h1, h2, h3, h4⟩ := airyMCoeff_vals
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2, h3, h4] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hp := Real.pi_pos
  have hy : 0 < -x := by linarith
  have hS : (1 : ℝ) / x ^ (3 * 0) + 5 / 32 / x ^ (3 * 1) + 1155 / 2048 / x ^ (3 * 2) +
      425425 / 65536 / x ^ (3 * 3) + 1301375075 / 8388608 / x ^ (3 * 4) =
      1 + -5 / 32 * (1 / (-x) ^ 3) + 1155 / 2048 * (1 / (-x) ^ 3) ^ 2 +
        -425425 / 65536 * (1 / (-x) ^ 3) ^ 3 + 1301375075 / 8388608 * (1 / (-x) ^ 3) ^ 4 := by
    field_simp
    ring
  rw [hS] at h
  set P := 1 + -5 / 32 * (1 / (-x) ^ 3) + 1155 / 2048 * (1 / (-x) ^ 3) ^ 2 +
    -425425 / 65536 * (1 / (-x) ^ 3) ^ 3 + 1301375075 / 8388608 * (1 / (-x) ^ 3) ^ 4
  have e : π * Real.sqrt (-x) * airyM x ^ 2 - P =
      -(π * Real.sqrt (-x)) * ((-1) ^ 5 * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * P)) := by
    field_simp
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg h.1]
  calc π * Real.sqrt (-x) * ((-1) ^ 5 * (airyM x ^ 2 - 1 / (π * Real.sqrt (-x)) * P))
      ≤ π * Real.sqrt (-x) * (1 / (π * Real.sqrt (-x)) * (airyMCoeff 5 / (-x) ^ (3 * 5))) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = airyMCoeff 5 * (1 / (-x) ^ 3) ^ 5 := by field_simp; ring

/-- `θ` has the form of `airy_phase_expansion`. -/
theorem airyTheta_expansion : ∃ L, Tendsto (fun x => airyTheta x - 2 / 3 * (-x) ^ (3 / 2 : ℝ))
    atBot (𝓝 L) ∧ ∃ K, ∀ x ≤ -1,
      |airyTheta x - (L + (2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * (5 / 32) * (-x) ^ (-3 / 2 : ℝ) -
        2 / 9 * (-1105 / 2048) * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * (414125 / 65536) *
        (-x) ^ (-15 / 2 : ℝ) - 2 / 21 * (-1282031525 / 8388608) * (-x) ^ (-21 / 2 : ℝ)))| ≤
        K * (-x) ^ (-27 / 2 : ℝ) :=
  airy_phase_expansion (α1 := -5 / 32) (α2 := 1155 / 2048) (α3 := -425425 / 65536)
    (α4 := 1301375075 / 8388608) (C := airyMCoeff 5) (ω := 27 / 32)
    (W := fun x => π * Real.sqrt (-x) * airyM x ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by
      refine (hasDerivAt_airyTheta x).congr_deriv ?_
      have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
      have := (airyM_pos x).ne'
      have := Real.pi_pos.ne'
      field_simp)
    (fun x hx => airyW_theta_approx hx)
    (fun x hx => by
      have h := (airyW_theta_bounds (by linarith : x < 0)).1
      have hu : 1 / (-x) ^ 3 ≤ 1 := by
        rw [div_le_one (pow_pos (by linarith) 3)]; exact one_le_pow₀ (by linarith)
      linarith)

/-- `θ − ⅔|x|^{3/2}`. -/
noncomputable def airyThetaD (x : ℝ) : ℝ := airyTheta x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)

theorem continuous_neg_rpow_three_halves : Continuous fun x : ℝ => (-x) ^ (3 / 2 : ℝ) :=
  (Real.continuous_rpow_const (by norm_num)).comp continuous_neg

theorem continuous_airyThetaD : Continuous airyThetaD :=
  continuous_airyTheta.sub (continuous_const.mul continuous_neg_rpow_three_halves)

theorem hasDerivAt_airyThetaD {x : ℝ} (hx : x < 0) :
    HasDerivAt airyThetaD (-1 / (π * airyM x ^ 2) + Real.sqrt (-x)) x := by
  have h := (hasDerivAt_airyTheta x).sub ((hasDerivAt_neg_rpow hx (3 / 2)).const_mul (2 / 3))
  refine h.congr_deriv ?_
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

theorem airyThetaD_zero : airyThetaD 0 = π / 6 := by
  simp [airyThetaD, airyTheta_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

/-- `π/6 ≤ θ(x) − ⅔|x|^{3/2} ≤ π/6 + 2` for `x ≤ −1`. -/
theorem airyThetaD_bounds {x : ℝ} (hx : x ≤ -1) :
    π / 6 ≤ airyThetaD x ∧ airyThetaD x ≤ π / 6 + 2 := by
  have hcont := continuous_airyThetaD
  -- lower bound: `θ − ζ` decreases on `x ≤ 0`
  have hanti : AntitoneOn airyThetaD (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
      (fun y hy => by
        rw [interior_Iic] at hy
        exact (hasDerivAt_airyThetaD hy).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Iic] at hy
    have hy' : y < 0 := hy
    rw [(hasDerivAt_airyThetaD hy').deriv]
    have hW := (airyW_theta_bounds hy').2
    have hM := airyM_pos y
    have hp := Real.pi_pos
    rw [div_add' _ _ _ (by positivity), div_nonpos_iff]
    right
    exact ⟨by nlinarith, by positivity⟩
  have hlow : π / 6 ≤ airyThetaD x := by
    rw [← airyThetaD_zero]
    exact hanti (show x ∈ Set.Iic (0 : ℝ) by simp; linarith)
      (show (0 : ℝ) ∈ Set.Iic (0 : ℝ) from le_rfl) (by linarith)
  refine ⟨hlow, ?_⟩
  -- `πM(−1)² ≥ 27/32`
  have hM1 : 27 / 32 ≤ π * airyM (-1) ^ 2 := by
    have := (airyW_theta_bounds (by norm_num : (-1 : ℝ) < 0)).1
    norm_num at this
    linarith
  -- on `[−1, 0]`, `(θ − ζ)′ ≥ −32/27`
  have hmid : airyThetaD (-1) ≤ π / 6 + 32 / 27 := by
    have hmono : MonotoneOn (fun y => airyThetaD y + 32 / 27 * y) (Icc (-1) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.add (continuous_const.mul continuous_id)).continuousOn
        (fun y hy => by
          rw [interior_Icc] at hy
          exact ((hasDerivAt_airyThetaD hy.2).add ((hasDerivAt_id y).const_mul _)).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      rw [interior_Icc] at hy
      rw [show (fun y => airyThetaD y + 32 / 27 * y) = airyThetaD + fun y => 32 / 27 * id y from rfl,
        ((hasDerivAt_airyThetaD hy.2).add ((hasDerivAt_id y).const_mul (32 / 27))).deriv]
      have hMy : airyM (-1) ≤ airyM y := airyM_strictMono.monotone hy.1.le
      have hp := Real.pi_pos
      have h1 : 27 / 32 ≤ π * airyM y ^ 2 := by
        have := pow_le_pow_left₀ (airyM_pos (-1)).le hMy 2
        nlinarith
      have h2 : 1 / (π * airyM y ^ 2) ≤ 32 / 27 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have := Real.sqrt_nonneg (-y)
      have e : -1 / (π * airyM y ^ 2) = -(1 / (π * airyM y ^ 2)) := by ring
      simp only [mul_one]
      linarith
    have := hmono (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 by constructor <;> norm_num)
      (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 by constructor <;> norm_num) (by norm_num)
    simp only [airyThetaD_zero, mul_zero, add_zero] at this
    linarith
  -- on `x ≤ −1`, `(θ − ζ)′ ≥ −(5/27)|x|^{−5/2}`
  have htail : MonotoneOn (fun y => airyThetaD y + 10 / 81 * (-y) ^ (-3 / 2 : ℝ)) (Iic (-1)) := by
    have hd : ∀ y < 0, HasDerivAt (fun y => airyThetaD y + 10 / 81 * (-y) ^ (-3 / 2 : ℝ))
        ((-1 / (π * airyM y ^ 2) + Real.sqrt (-y)) +
          10 / 81 * -(-3 / 2 * (-y) ^ ((-3 / 2 : ℝ) - 1))) y := fun y hy =>
      (hasDerivAt_airyThetaD hy).add ((hasDerivAt_neg_rpow hy _).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun y hy => (hd y (by simp at hy; linarith)).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Iic] at hy
        exact (hd y (by simp at hy; linarith)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Iic] at hy
    have hy' : y < -1 := hy
    rw [(hd y (by linarith)).deriv]
    obtain ⟨hw1, hw2⟩ := airyW_theta_bounds (by linarith : y < 0)
    have hp := Real.pi_pos
    have hM := airyM_pos y
    rw [show (-3 / 2 : ℝ) - 1 = ((-5 : ℤ) : ℝ) / 2 by norm_num, neg_rpow_half_eq (by linarith)]
    have hs : 0 < Real.sqrt (-y) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (-y) ^ 2 = -y := Real.sq_sqrt (by linarith)
    generalize hsd : Real.sqrt (-y) = s at hs hs2 hw1 hw2 ⊢
    rw [← hs2] at hw1
    have hs1 : 1 ≤ s := by nlinarith
    set m := airyM y ^ 2 with hm
    have hm0 : 0 < m := by positivity
    set W := π * s * m with hW
    have hu : 1 / (s ^ 2) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (one_le_pow₀ hs1)
    have hw : 27 / 32 ≤ W := by linarith
    have e1 : -1 / (π * m) = -(s / W) := by rw [hW]; field_simp
    have e2 : s * (1 / (s ^ 2) ^ 3) = (s ^ 5)⁻¹ := by field_simp
    have e3 : (s ^ (-5 : ℤ)) = (s ^ 5)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [e1, e3]
    have key : s / W - s ≤ 5 / 27 * (s ^ 5)⁻¹ := by
      have ht : 0 < (s ^ 5)⁻¹ := by positivity
      rw [div_sub' (by positivity), div_le_iff₀ (by positivity)]
      have h1 : s * (1 - W) ≤ 5 / 32 * (s ^ 5)⁻¹ := by
        rw [← e2]; nlinarith
      nlinarith
    linarith
  have h1 := htail (show x ∈ Set.Iic (-1 : ℝ) from hx) (show (-1 : ℝ) ∈ Set.Iic (-1 : ℝ) from le_rfl) hx
  simp only [neg_neg, Real.one_rpow, mul_one] at h1
  have h2 : 0 ≤ 10 / 81 * (-x) ^ (-3 / 2 : ℝ) := by
    have : (0 : ℝ) < -x := by linarith
    positivity
  linarith

/-- `√(π|x|^{1/2}m²) = π^{1/2}|x|^{1/4}m`. -/
theorem sqrt_pi_sqrt_mul_sq {y m : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m) :
    Real.sqrt (π * Real.sqrt y * m ^ 2) = Real.sqrt π * y ^ (1 / 4 : ℝ) * m := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hm,
    show Real.sqrt (Real.sqrt y) = y ^ (1 / 4 : ℝ) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy]; norm_num]

theorem tendsto_one_div_neg_cube : Tendsto (fun x : ℝ => 1 / (-x) ^ 3) atBot (𝓝 0) := by
  have := ((tendsto_pow_atTop (α := ℝ) (by norm_num : (3 : ℕ) ≠ 0)).comp
    tendsto_neg_atBot_atTop).inv_tendsto_atTop
  refine this.congr fun x => ?_
  simp [Function.comp]

/-- `cos(θ(x) − ⅔|x|^{3/2} − π/4) → 1` (9.7.9, 9.7.11). -/
theorem tendsto_cos_airyThetaD :
    Tendsto (fun x => Real.cos (airyThetaD x - π / 4)) atBot (𝓝 1) := by
  set K2 := airyU 2 / ((1 / 2) ^ 6 * Real.sqrt (1 / 2)) with hK2
  have herr := (tendsto_airy_err (airyU 1) K2).comp tendsto_neg_atBot_atTop
  have hb : Tendsto (fun x : ℝ => 2 * (2 * (airyU 1 / airyXi (-x) + K2 / airyXi (-x) ^ 2) +
      5 / 32 * (1 / (-x) ^ 3))) atBot (𝓝 0) := by
    have := ((herr.const_mul 2).add (tendsto_one_div_neg_cube.const_mul (5 / 32))).const_mul 2
    simp only [mul_zero, add_zero] at this
    exact this
  have hsq : Tendsto (fun x => Real.cos (airyThetaD x - π / 4) - 1) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_le_atBot (-1)] with x hx
    have hy : 0 < -x := by linarith
    have hξ := airyXi_pos hy
    obtain ⟨hw1, hw2⟩ := airyW_theta_bounds (by linarith : x < 0)
    have hA := airyAi_neg_real_approx hy
    have hB := airyBi_neg_real_approx hy
    rw [neg_neg] at hA hB
    have hu : 1 / (-x) ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos hy 3)]; exact one_le_pow₀ (by linarith)
    have hk : 0 ≤ airyU 1 / airyXi (-x) := div_nonneg (airyU_pos 1).le hξ.le
    have hE : airyU 2 / (airyXi (-x) ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) =
        K2 / airyXi (-x) ^ 2 := by rw [hK2]; ring
    rw [hE] at hA hB
    have hD : airyThetaD x - π / 4 = airyTheta x - (airyXi (-x) + π / 4) := by
      unfold airyThetaD airyXi; ring
    rw [Real.norm_eq_abs, hD]
    refine cos_sub_near_one (W := π * Real.sqrt (-x) * airyM x ^ 2)
      (A := Real.sqrt π * (-x) ^ (1 / 4 : ℝ) * Airy.Ai x)
      (B := Real.sqrt π * (-x) ^ (1 / 4 : ℝ) * Airy.Bi x) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩) ?_ ?_ ?_ ?_
    · rw [sqrt_pi_sqrt_mul_sq hy.le (airyM_pos x).le, dlmf_9_8_1 x]; ring
    · rw [sqrt_pi_sqrt_mul_sq hy.le (airyM_pos x).le, dlmf_9_8_2 x]; ring
    · rw [show airyXi (-x) + π / 4 = airyXi (-x) - π / 4 + π / 2 by ring,
        Real.sin_add_pi_div_two]
      have hs := abs_mul (Real.sin (airyXi (-x) - π / 4)) (airyU 1 / airyXi (-x))
      have hs1 : |Real.sin (airyXi (-x) - π / 4)| * |airyU 1 / airyXi (-x)| ≤
          airyU 1 / airyXi (-x) := by
        rw [abs_of_nonneg hk]
        exact mul_le_of_le_one_left hk (Real.abs_sin_le_one _)
      have := abs_sub_le (Real.sqrt π * (-x) ^ (1 / 4 : ℝ) * Airy.Ai x)
        (Real.cos (airyXi (-x) - π / 4) + Real.sin (airyXi (-x) - π / 4) *
          (airyU 1 / airyXi (-x))) (Real.cos (airyXi (-x) - π / 4))
      rw [show Real.cos (airyXi (-x) - π / 4) + Real.sin (airyXi (-x) - π / 4) *
        (airyU 1 / airyXi (-x)) - Real.cos (airyXi (-x) - π / 4) =
        Real.sin (airyXi (-x) - π / 4) * (airyU 1 / airyXi (-x)) by ring] at this
      linarith
    · rw [show airyXi (-x) + π / 4 = airyXi (-x) - π / 4 + π / 2 by ring,
        Real.cos_add_pi_div_two]
      have hs := abs_mul (Real.cos (airyXi (-x) - π / 4)) (airyU 1 / airyXi (-x))
      have hs1 : |Real.cos (airyXi (-x) - π / 4)| * |airyU 1 / airyXi (-x)| ≤
          airyU 1 / airyXi (-x) := by
        rw [abs_of_nonneg hk]
        exact mul_le_of_le_one_left hk (Real.abs_cos_le_one _)
      have := abs_sub_le (Real.sqrt π * (-x) ^ (1 / 4 : ℝ) * Airy.Bi x)
        (-Real.sin (airyXi (-x) - π / 4) + Real.cos (airyXi (-x) - π / 4) *
          (airyU 1 / airyXi (-x))) (-Real.sin (airyXi (-x) - π / 4))
      rw [show -Real.sin (airyXi (-x) - π / 4) + Real.cos (airyXi (-x) - π / 4) *
        (airyU 1 / airyXi (-x)) - -Real.sin (airyXi (-x) - π / 4) =
        Real.cos (airyXi (-x) - π / 4) * (airyU 1 / airyXi (-x)) by ring] at this
      linarith
  simpa using hsq.add_const 1

/-- The constant in the `θ` expansion is `π/4`. -/
theorem tendsto_airyThetaD : Tendsto airyThetaD atBot (𝓝 (π / 4)) := by
  obtain ⟨L, hL, -⟩ := airyTheta_expansion
  have hL' : Tendsto airyThetaD atBot (𝓝 L) := hL
  have h1 : Tendsto (fun x => Real.cos (airyThetaD x - π / 4)) atBot (𝓝 (Real.cos (L - π / 4))) :=
    (Real.continuous_cos.tendsto _).comp (hL'.sub_const (π / 4))
  have hcos := tendsto_nhds_unique h1 tendsto_cos_airyThetaD
  have hlo : π / 6 ≤ L := ge_of_tendsto hL' (by
    filter_upwards [eventually_le_atBot (-1)] with x hx using (airyThetaD_bounds hx).1)
  have hhi : L ≤ π / 6 + 2 := le_of_tendsto hL' (by
    filter_upwards [eventually_le_atBot (-1)] with x hx using (airyThetaD_bounds hx).2)
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  rw [eq_of_cos_sub_eq_one hcos ⟨hlo, hhi⟩ ⟨by linarith, by linarith⟩ (by linarith)] at hL'
  exact hL'


/-- `⅔|x|^{3/2}(1 + c₁x^{−3} + ⋯ + c₄x^{−12})` as powers of `|x|`. -/
theorem phase_poly_eq {x : ℝ} (hx : x < 0) (c1 c2 c3 c4 : ℝ) :
    2 / 3 * (-x) ^ (3 / 2 : ℝ) * (1 + c1 / x ^ 3 + c2 / x ^ 6 + c3 / x ^ 9 + c4 / x ^ 12) =
      2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * c1 * (-x) ^ (-3 / 2 : ℝ) +
        2 / 3 * c2 * (-x) ^ (-9 / 2 : ℝ) - 2 / 3 * c3 * (-x) ^ (-15 / 2 : ℝ) +
        2 / 3 * c4 * (-x) ^ (-21 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = ((3 : ℤ) : ℝ) / 2 by norm_num,
    show (-3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) / 2 by norm_num,
    show (-9 / 2 : ℝ) = ((-9 : ℤ) : ℝ) / 2 by norm_num,
    show (-15 / 2 : ℝ) = ((-15 : ℤ) : ℝ) / 2 by norm_num,
    show (-21 / 2 : ℝ) = ((-21 : ℤ) : ℝ) / 2 by norm_num]
  simp only [neg_rpow_half_eq hx]
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hy : x = -Real.sqrt (-x) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; ring
  generalize Real.sqrt (-x) = s at hs hy ⊢
  subst hy
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- **DLMF 9.8.22**: `θ(x) − ⅔(−x)^{3/2} → π/4` as `x → −∞`, and
`θ(x) = π/4 + ⅔(−x)^{3/2}(1 + (5/32)x^{−3} + (1105/6144)x^{−6} + (82825/65536)x^{−9}
+ (1282031525/58720256)x^{−12}) + O((−x)^{−27/2})`. -/
theorem dlmf_9_8_22 :
    Tendsto (fun x => airyTheta x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)) atBot (𝓝 (π / 4)) ∧
      ∃ K, ∀ x ≤ -1, |airyTheta x - (π / 4 + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 + 5 / 32 / x ^ 3 + 1105 / 6144 / x ^ 6 + 82825 / 65536 / x ^ 9 +
          1282031525 / 58720256 / x ^ 12))| ≤ K * (-x) ^ (-27 / 2 : ℝ) := by
  obtain ⟨L, hL, K, hK⟩ := airyTheta_expansion
  have hLe : L = π / 4 := tendsto_nhds_unique hL tendsto_airyThetaD
  subst hLe
  refine ⟨hL, K, fun x hx => ?_⟩
  rw [phase_poly_eq (by linarith : x < 0)]
  convert hK x hx using 3
  ring

/-! ### `ϕ` -/

/-- `W = πN²/|x|^{1/2}` lies in `[1, 1 + (7/32)|x|^{−3}]` (9.8.21, `n = 1, 2`). -/
theorem airyW_phi_bounds {x : ℝ} (hx : x < 0) :
    1 ≤ π * airyN x ^ 2 / Real.sqrt (-x) ∧
      π * airyN x ^ 2 / Real.sqrt (-x) ≤ 1 + 7 / 32 * (1 / (-x) ^ 3) := by
  have h1 := (dlmf_9_8_21 hx (n := 1) le_rfl).1
  have h2 := (dlmf_9_8_21 hx (n := 2) (by norm_num)).1
  obtain ⟨c0, c1, -, -, -⟩ := airyMCoeff_vals
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, c0, c1] at h1 h2
  norm_num at h1 h2
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hp := Real.pi_pos
  have hx' : x ≠ 0 := hx.ne
  have hy3 : 0 < (-x) ^ 3 := pow_pos (by linarith) 3
  constructor
  · rw [le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left h1 hp.le
    field_simp at this
    linarith
  · rw [div_le_iff₀ hs]
    have := mul_le_mul_of_nonneg_left h2 hp.le
    have e : x ^ 3 = -(-x) ^ 3 := by ring
    rw [e] at this
    field_simp at this ⊢
    nlinarith

/-- `W = πN²/|x|^{1/2} = P(u) + O(u⁵)` (9.8.21, `n = 5`). -/
theorem airyW_phi_approx {x : ℝ} (hx : x ≤ -1) :
    |π * airyN x ^ 2 / Real.sqrt (-x) - (1 + 7 / 32 * (1 / (-x) ^ 3) +
      -1365 / 2048 * (1 / (-x) ^ 3) ^ 2 + 475475 / 65536 * (1 / (-x) ^ 3) ^ 3 +
      -1414538125 / 8388608 * (1 / (-x) ^ 3) ^ 4)| ≤
      airyMCoeff 5 * (31 / 29) * (1 / (-x) ^ 3) ^ 5 := by
  have hx0 : x < 0 := by linarith
  have hx' : x ≠ 0 := hx0.ne
  have h := dlmf_9_8_21 hx0 (n := 5) (by norm_num)
  obtain ⟨c0, c1, c2, c3, c4⟩ := airyMCoeff_vals
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, c0, c1, c2, c3, c4] at h
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hp := Real.pi_pos
  set P := 1 + 7 / 32 * (1 / (-x) ^ 3) + -1365 / 2048 * (1 / (-x) ^ 3) ^ 2 +
    475475 / 65536 * (1 / (-x) ^ 3) ^ 3 + -1414538125 / 8388608 * (1 / (-x) ^ 3) ^ 4 with hP
  have hS : 1 * ((1 + 6 * ((0 : ℕ) : ℝ)) / (1 - 6 * ((0 : ℕ) : ℝ))) / x ^ (3 * 0) +
      5 / 32 * ((1 + 6 * ((1 : ℕ) : ℝ)) / (1 - 6 * ((1 : ℕ) : ℝ))) / x ^ (3 * 1) +
      1155 / 2048 * ((1 + 6 * ((2 : ℕ) : ℝ)) / (1 - 6 * ((2 : ℕ) : ℝ))) / x ^ (3 * 2) +
      425425 / 65536 * ((1 + 6 * ((3 : ℕ) : ℝ)) / (1 - 6 * ((3 : ℕ) : ℝ))) / x ^ (3 * 3) +
      1301375075 / 8388608 * ((1 + 6 * ((4 : ℕ) : ℝ)) / (1 - 6 * ((4 : ℕ) : ℝ))) / x ^ (3 * 4) =
      P := by
    simp only [hP]
    push_cast
    field_simp
    ring
  rw [hS] at h
  have e : π * airyN x ^ 2 / Real.sqrt (-x) - P =
      π / Real.sqrt (-x) * ((-1) ^ (5 + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π * P)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity), abs_of_nonneg h.1]
  calc π / Real.sqrt (-x) * ((-1) ^ (5 + 1) * (airyN x ^ 2 - Real.sqrt (-x) / π * P))
      ≤ π / Real.sqrt (-x) * (Real.sqrt (-x) / π * (airyMCoeff 5 *
          ((6 * ((5 : ℕ) : ℝ) + 1) / (6 * ((5 : ℕ) : ℝ) - 1)) / (-x) ^ (3 * 5))) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = airyMCoeff 5 * (31 / 29) * (1 / (-x) ^ 3) ^ 5 := by
        push_cast
        field_simp
        ring

/-- `ϕ` has the form of `airy_phase_expansion`. -/
theorem airyPhi_expansion : ∃ L, Tendsto (fun x => airyPhi x - 2 / 3 * (-x) ^ (3 / 2 : ℝ))
    atBot (𝓝 L) ∧ ∃ K, ∀ x ≤ -1,
      |airyPhi x - (L + (2 / 3 * (-x) ^ (3 / 2 : ℝ) - 2 / 3 * (-7 / 32) * (-x) ^ (-3 / 2 : ℝ) -
        2 / 9 * (1463 / 2048) * (-x) ^ (-9 / 2 : ℝ) - 2 / 15 * (-495271 / 65536) *
        (-x) ^ (-15 / 2 : ℝ) - 2 / 21 * (1445713003 / 8388608) * (-x) ^ (-21 / 2 : ℝ)))| ≤
        K * (-x) ^ (-27 / 2 : ℝ) :=
  airy_phase_expansion (α1 := 7 / 32) (α2 := -1365 / 2048) (α3 := 475475 / 65536)
    (α4 := -1414538125 / 8388608) (C := airyMCoeff 5 * (31 / 29)) (ω := 1)
    (W := fun x => π * airyN x ^ 2 / Real.sqrt (-x))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => by
      refine (hasDerivAt_airyPhi x).congr_deriv ?_
      have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
      have hs2 : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
      have := (airyN_pos x).ne'
      have := Real.pi_pos.ne'
      field_simp
      linarith)
    (fun x hx => airyW_phi_approx hx)
    (fun x hx => (airyW_phi_bounds (by linarith : x < 0)).1)

/-- `ϕ − ⅔|x|^{3/2}`. -/
noncomputable def airyPhiD (x : ℝ) : ℝ := airyPhi x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)

theorem continuous_airyPhiD : Continuous airyPhiD :=
  continuous_airyPhi.sub (continuous_const.mul continuous_neg_rpow_three_halves)

theorem hasDerivAt_airyPhiD {x : ℝ} (hx : x < 0) :
    HasDerivAt airyPhiD (x / (π * airyN x ^ 2) + Real.sqrt (-x)) x := by
  have h := (hasDerivAt_airyPhi x).sub ((hasDerivAt_neg_rpow hx (3 / 2)).const_mul (2 / 3))
  refine h.congr_deriv ?_
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

theorem airyPhiD_zero : airyPhiD 0 = -(π / 6) := by
  simp [airyPhiD, airyPhi_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

/-- `−π/6 − 2 ≤ ϕ(x) − ⅔|x|^{3/2} ≤ −π/6` for `x ≤ −1`. -/
theorem airyPhiD_bounds {x : ℝ} (hx : x ≤ -1) :
    -(π / 6) - 2 ≤ airyPhiD x ∧ airyPhiD x ≤ -(π / 6) := by
  have hcont := continuous_airyPhiD
  -- upper bound: `ϕ − ζ` increases on `x ≤ 0`
  have hmono : MonotoneOn airyPhiD (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont.continuousOn
      (fun y hy => by
        rw [interior_Iic] at hy
        exact (hasDerivAt_airyPhiD hy).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Iic] at hy
    have hy' : y < 0 := hy
    rw [(hasDerivAt_airyPhiD hy').deriv]
    have hW := (airyW_phi_bounds hy').1
    have hs : 0 < Real.sqrt (-y) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (-y) ^ 2 = -y := Real.sq_sqrt (by linarith)
    have hN := airyN_pos y
    have hp := Real.pi_pos
    rw [le_div_iff₀ hs] at hW
    have hπN : 0 < π * airyN y ^ 2 := by positivity
    rw [div_add' _ _ _ hπN.ne']
    refine div_nonneg ?_ hπN.le
    nlinarith
  have hup : airyPhiD x ≤ -(π / 6) := by
    rw [← airyPhiD_zero]
    exact hmono (show x ∈ Set.Iic (0 : ℝ) by simp; linarith)
      (show (0 : ℝ) ∈ Set.Iic (0 : ℝ) from le_rfl) (by linarith)
  refine ⟨?_, hup⟩
  -- on `[−1, 0]`, `(ϕ − ζ)′ ≤ 1`
  have hmid : -(π / 6) - 1 ≤ airyPhiD (-1) := by
    have hanti : AntitoneOn (fun y => airyPhiD y - 1 * y) (Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun y hy => by
          rw [interior_Icc] at hy
          exact ((hasDerivAt_airyPhiD hy.2).sub
            ((hasDerivAt_id y).const_mul _)).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      rw [interior_Icc] at hy
      rw [show (fun y => airyPhiD y - 1 * y) = airyPhiD - fun y => 1 * id y from rfl,
        ((hasDerivAt_airyPhiD hy.2).sub ((hasDerivAt_id y).const_mul 1)).deriv]
      have hN := airyN_pos y
      have hp := Real.pi_pos
      have h1 : y / (π * airyN y ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hy.2.le (by positivity)
      have h2 : Real.sqrt (-y) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith [hy.1]
      simp only [mul_one]
      linarith
    have := hanti (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 by constructor <;> norm_num)
      (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 by constructor <;> norm_num) (by norm_num)
    simp only [airyPhiD_zero, mul_zero, sub_zero] at this
    linarith
  -- on `x ≤ −1`, `(ϕ − ζ)′ ≤ (7/32)|x|^{−5/2}`
  have htail : AntitoneOn (fun y => airyPhiD y - 7 / 48 * (-y) ^ (-3 / 2 : ℝ)) (Iic (-1)) := by
    have hd : ∀ y < 0, HasDerivAt (fun y => airyPhiD y - 7 / 48 * (-y) ^ (-3 / 2 : ℝ))
        ((y / (π * airyN y ^ 2) + Real.sqrt (-y)) -
          7 / 48 * -(-3 / 2 * (-y) ^ ((-3 / 2 : ℝ) - 1))) y := fun y hy =>
      (hasDerivAt_airyPhiD hy).sub ((hasDerivAt_neg_rpow hy _).const_mul _)
    refine antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun y hy => (hd y (by simp at hy; linarith)).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Iic] at hy
        exact (hd y (by simp at hy; linarith)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Iic] at hy
    have hy' : y < -1 := hy
    rw [(hd y (by linarith)).deriv]
    obtain ⟨hw1, hw2⟩ := airyW_phi_bounds (by linarith : y < 0)
    have hp := Real.pi_pos
    have hN := airyN_pos y
    rw [show (-3 / 2 : ℝ) - 1 = ((-5 : ℤ) : ℝ) / 2 by norm_num, neg_rpow_half_eq (by linarith)]
    have hs : 0 < Real.sqrt (-y) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (-y) ^ 2 = -y := Real.sq_sqrt (by linarith)
    have hyx : y = -Real.sqrt (-y) ^ 2 := by linarith
    generalize hsd : Real.sqrt (-y) = s at hs hs2 hw1 hw2 hyx ⊢
    rw [← hs2] at hw2
    have hs1 : 1 ≤ s := by nlinarith
    set m := airyN y ^ 2 with hm
    have hm0 : 0 < m := by positivity
    set W := π * m / s with hW
    have e1 : y / (π * m) = -(s / W) := by rw [hW, hyx]; field_simp
    have e2 : s * (1 / (s ^ 2) ^ 3) = (s ^ 5)⁻¹ := by field_simp
    have e3 : (s ^ (-5 : ℤ)) = (s ^ 5)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [e1, e3]
    have key : s - s / W ≤ 7 / 32 * (s ^ 5)⁻¹ := by
      have hW0 : 0 < W := by linarith
      have h1 : s * (W - 1) ≤ 7 / 32 * (s ^ 5)⁻¹ := by rw [← e2]; nlinarith
      rw [sub_div' (by positivity), div_le_iff₀ hW0]
      have ht : 0 < (s ^ 5)⁻¹ := by positivity
      nlinarith
    linarith
  have h1 := htail (show x ∈ Set.Iic (-1 : ℝ) from hx) (show (-1 : ℝ) ∈ Set.Iic (-1 : ℝ) from le_rfl) hx
  simp only [neg_neg, Real.one_rpow, mul_one] at h1
  have h2 : 0 ≤ 7 / 48 * (-x) ^ (-3 / 2 : ℝ) := by
    have : (0 : ℝ) < -x := by linarith
    positivity
  linarith

/-- `√(πn²/|x|^{1/2}) = π^{1/2}|x|^{−1/4}n`. -/
theorem sqrt_pi_mul_sq_div_sqrt {y n : ℝ} (hy : 0 < y) (hn : 0 ≤ n) :
    Real.sqrt (π * n ^ 2 / Real.sqrt y) = Real.sqrt π / y ^ (1 / 4 : ℝ) * n := by
  rw [Real.sqrt_div' _ (Real.sqrt_nonneg _), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hn,
    show Real.sqrt (Real.sqrt y) = y ^ (1 / 4 : ℝ) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le]; norm_num]
  ring

/-- `cos(ϕ(x) − ⅔|x|^{3/2} + π/4) → 1` (9.7.10, 9.7.12). -/
theorem tendsto_cos_airyPhiD :
    Tendsto (fun x => Real.cos (airyPhiD x + π / 4)) atBot (𝓝 1) := by
  set K3 := (airyU 2 + 7 / 6 * airyU 1) / ((1 / 2) ^ 6 * Real.sqrt (1 / 2)) with hK3
  have herr := (tendsto_airy_err |airyV 1| K3).comp tendsto_neg_atBot_atTop
  have hb : Tendsto (fun x : ℝ => 2 * (2 * (|airyV 1| / airyXi (-x) + K3 / airyXi (-x) ^ 2) +
      7 / 32 * (1 / (-x) ^ 3))) atBot (𝓝 0) := by
    have := ((herr.const_mul 2).add (tendsto_one_div_neg_cube.const_mul (7 / 32))).const_mul 2
    simp only [mul_zero, add_zero] at this
    exact this
  have hsq : Tendsto (fun x => Real.cos (airyPhiD x + π / 4) - 1) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_le_atBot (-1)] with x hx
    have hy : 0 < -x := by linarith
    have hξ := airyXi_pos hy
    obtain ⟨hw1, hw2⟩ := airyW_phi_bounds (by linarith : x < 0)
    have hA := airyAiD_neg_real_approx hy
    have hB := airyBiD_neg_real_approx hy
    rw [neg_neg] at hA hB
    have hk : 0 ≤ |airyV 1| / airyXi (-x) := div_nonneg (abs_nonneg _) hξ.le
    have hk' : |airyV 1 / airyXi (-x)| = |airyV 1| / airyXi (-x) := by
      rw [abs_div, abs_of_pos hξ]
    have hE : (airyU 2 + 7 / 6 * airyU 1) / (airyXi (-x) ^ 2 * (1 / 2) ^ 6 * Real.sqrt (1 / 2)) =
        K3 / airyXi (-x) ^ 2 := by rw [hK3]; ring
    rw [hE] at hA hB
    have hD : airyPhiD x + π / 4 = airyPhi x - (airyXi (-x) - π / 4) := by
      unfold airyPhiD airyXi; ring
    rw [Real.norm_eq_abs, hD]
    refine cos_sub_near_one (W := π * airyN x ^ 2 / Real.sqrt (-x))
      (A := Real.sqrt π / (-x) ^ (1 / 4 : ℝ) * Airy.AiD x)
      (B := Real.sqrt π / (-x) ^ (1 / 4 : ℝ) * Airy.BiD x) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩) ?_ ?_ ?_ ?_
    · rw [sqrt_pi_mul_sq_div_sqrt hy (airyN_pos x).le, dlmf_9_8_5 x]; ring
    · rw [sqrt_pi_mul_sq_div_sqrt hy (airyN_pos x).le, dlmf_9_8_6 x]; ring
    · have hs1 : |Real.cos (airyXi (-x) - π / 4) * (airyV 1 / airyXi (-x))| ≤
          |airyV 1| / airyXi (-x) := by
        rw [abs_mul, hk']
        exact mul_le_of_le_one_left hk (Real.abs_cos_le_one _)
      have := abs_sub_le (Real.sqrt π / (-x) ^ (1 / 4 : ℝ) * Airy.AiD x)
        (Real.sin (airyXi (-x) - π / 4) - Real.cos (airyXi (-x) - π / 4) *
          (airyV 1 / airyXi (-x))) (Real.sin (airyXi (-x) - π / 4))
      rw [show Real.sin (airyXi (-x) - π / 4) - Real.cos (airyXi (-x) - π / 4) *
        (airyV 1 / airyXi (-x)) - Real.sin (airyXi (-x) - π / 4) =
        -(Real.cos (airyXi (-x) - π / 4) * (airyV 1 / airyXi (-x))) by ring, abs_neg] at this
      linarith
    · have hs1 : |Real.sin (airyXi (-x) - π / 4) * (airyV 1 / airyXi (-x))| ≤
          |airyV 1| / airyXi (-x) := by
        rw [abs_mul, hk']
        exact mul_le_of_le_one_left hk (Real.abs_sin_le_one _)
      have := abs_sub_le (Real.sqrt π / (-x) ^ (1 / 4 : ℝ) * Airy.BiD x)
        (Real.cos (airyXi (-x) - π / 4) + Real.sin (airyXi (-x) - π / 4) *
          (airyV 1 / airyXi (-x))) (Real.cos (airyXi (-x) - π / 4))
      rw [show Real.cos (airyXi (-x) - π / 4) + Real.sin (airyXi (-x) - π / 4) *
        (airyV 1 / airyXi (-x)) - Real.cos (airyXi (-x) - π / 4) =
        Real.sin (airyXi (-x) - π / 4) * (airyV 1 / airyXi (-x)) by ring] at this
      linarith
  simpa using hsq.add_const 1

/-- The constant in the `ϕ` expansion is `−π/4`. -/
theorem tendsto_airyPhiD : Tendsto airyPhiD atBot (𝓝 (-(π / 4))) := by
  obtain ⟨L, hL, -⟩ := airyPhi_expansion
  have hL' : Tendsto airyPhiD atBot (𝓝 L) := hL
  have h1 : Tendsto (fun x => Real.cos (airyPhiD x + π / 4)) atBot (𝓝 (Real.cos (L + π / 4))) :=
    (Real.continuous_cos.tendsto _).comp (hL'.add_const (π / 4))
  have hcos := tendsto_nhds_unique h1 tendsto_cos_airyPhiD
  have hlo : -(π / 6) - 2 ≤ L := ge_of_tendsto hL' (by
    filter_upwards [eventually_le_atBot (-1)] with x hx using (airyPhiD_bounds hx).1)
  have hhi : L ≤ -(π / 6) := le_of_tendsto hL' (by
    filter_upwards [eventually_le_atBot (-1)] with x hx using (airyPhiD_bounds hx).2)
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  rw [show L + π / 4 = L - -(π / 4) by ring] at hcos
  rw [eq_of_cos_sub_eq_one hcos ⟨hlo, hhi⟩ ⟨by linarith, by linarith⟩ (by linarith)] at hL'
  exact hL'

/-- **DLMF 9.8.23**: `ϕ(x) − ⅔(−x)^{3/2} → −π/4` as `x → −∞`, and
`ϕ(x) = −π/4 + ⅔(−x)^{3/2}(1 − (7/32)x^{−3} − (1463/6144)x^{−6} − (495271/327680)x^{−9}
− (206530429/8388608)x^{−12}) + O((−x)^{−27/2})`. -/
theorem dlmf_9_8_23 :
    Tendsto (fun x => airyPhi x - 2 / 3 * (-x) ^ (3 / 2 : ℝ)) atBot (𝓝 (-(π / 4))) ∧
      ∃ K, ∀ x ≤ -1, |airyPhi x - (-(π / 4) + 2 / 3 * (-x) ^ (3 / 2 : ℝ) *
        (1 - 7 / 32 / x ^ 3 - 1463 / 6144 / x ^ 6 - 495271 / 327680 / x ^ 9 -
          206530429 / 8388608 / x ^ 12))| ≤ K * (-x) ^ (-27 / 2 : ℝ) := by
  obtain ⟨L, hL, K, hK⟩ := airyPhi_expansion
  have hLe : L = -(π / 4) := tendsto_nhds_unique hL tendsto_airyPhiD
  subst hLe
  refine ⟨hL, K, fun x hx => ?_⟩
  rw [show (1 : ℝ) - 7 / 32 / x ^ 3 - 1463 / 6144 / x ^ 6 - 495271 / 327680 / x ^ 9 -
    206530429 / 8388608 / x ^ 12 = 1 + -7 / 32 / x ^ 3 + -1463 / 6144 / x ^ 6 +
    -495271 / 327680 / x ^ 9 + -206530429 / 8388608 / x ^ 12 by ring,
    phase_poly_eq (by linarith : x < 0)]
  convert hK x hx using 3
  ring

end Azurite.DLMF
