/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Loc

@[expose] public section

/-!
# §7.13: from `v²` to `v`

Set `s₀ = 2iℓ`, `λ = √ℓ`, and `d̃ = −μ + (μ − 1)/(2s₀) = s₀ w̃` with `w̃ = iμ/(2ℓ) + (1 − μ)/(8ℓ²)`.
Put `v₀ = λ(1 + i)(1 + w̃/2 − w̃²/8)`; then `v₀² = s₀ + d̃ + s₀(−w̃³/8 + w̃⁴/64)`. Hence
`|v² − s₀ − d̃| ≤ Bμ²/ℓ²` gives `|v − v₀| = O(μ³/λ⁵)`, and the real and imaginary parts of `v₀`
are the three-term expansions of 7.13.1 up to `O(μ²/λ⁵)` (`sqrt_asymp`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- The three-term expansions `λ ∓ μ/(4λ) + (1 − μ + μ²/2)/(16λ³)` of 7.13.1. -/
noncomputable def zeroX (lam μ : ℝ) : ℝ :=
  lam - μ / (4 * lam) + (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3)
noncomputable def zeroY (lam μ : ℝ) : ℝ :=
  lam + μ / (4 * lam) + (1 - μ + μ ^ 2 / 2) / (16 * lam ^ 3)

/-- The auxiliary quantities `a = μ/(2ℓ)`, `b = (1 − μ)/(8ℓ²)`, `w̃ = ia + b`. -/
noncomputable def sqA (ℓ μ : ℝ) : ℝ := μ / (2 * ℓ)
noncomputable def sqB (ℓ μ : ℝ) : ℝ := (1 - μ) / (8 * ℓ ^ 2)
noncomputable def sqP (ℓ μ : ℝ) : ℝ :=
  1 + sqB ℓ μ / 2 + sqA ℓ μ ^ 2 / 8 - sqB ℓ μ ^ 2 / 8
noncomputable def sqQ (ℓ μ : ℝ) : ℝ := sqA ℓ μ / 2 - sqA ℓ μ * sqB ℓ μ / 4
noncomputable def sqW (ℓ μ : ℝ) : ℂ := sqA ℓ μ * I + sqB ℓ μ
/-- `v₀ = λ(1 + i)(1 + w̃/2 − w̃²/8)`. -/
noncomputable def sqV (ℓ μ : ℝ) : ℂ := √ℓ * (1 + I) * (sqP ℓ μ + sqQ ℓ μ * I)

theorem sqPQ (ℓ μ : ℝ) : (sqP ℓ μ : ℂ) + sqQ ℓ μ * I = 1 + sqW ℓ μ / 2 - sqW ℓ μ ^ 2 / 8 := by
  simp only [sqP, sqQ, sqW]; push_cast; ring_nf; rw [I_sq]; ring

theorem sq_s0w {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : ℝ) :
    ((2 * ℓ : ℝ) : ℂ) * I * sqW ℓ μ = -μ + (μ - 1) / (2 * (((2 * ℓ : ℝ) : ℂ) * I)) := by
  simp only [sqW, sqA, sqB]
  have : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring_nf
  rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
  ring

theorem sqV_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : ℝ) :
    sqV ℓ μ ^ 2 = ((2 * ℓ : ℝ) : ℂ) * I *
      (1 + sqW ℓ μ - sqW ℓ μ ^ 3 / 8 + sqW ℓ μ ^ 4 / 64) := by
  rw [sqV, sqPQ, mul_pow, mul_pow, show ((1 : ℂ) + I) ^ 2 = 2 * I by ring_nf; rw [I_sq]; ring,
    ← ofReal_pow, Real.sq_sqrt hℓ.le]
  push_cast
  ring

theorem sqV_re (ℓ μ : ℝ) : (sqV ℓ μ).re = √ℓ * (sqP ℓ μ - sqQ ℓ μ) := by
  simp [sqV]; ring

theorem sqV_im (ℓ μ : ℝ) : (sqV ℓ μ).im = √ℓ * (sqP ℓ μ + sqQ ℓ μ) := by
  simp [sqV]; ring

theorem sqV_re_sub {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : ℝ) :
    (sqV ℓ μ).re - zeroX (√ℓ) μ = √ℓ * (sqA ℓ μ * sqB ℓ μ / 4 - sqB ℓ μ ^ 2 / 8) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ ℓ = t ^ 2 :=
    ⟨√ℓ, Real.sqrt_pos.2 hℓ, (Real.sq_sqrt hℓ.le).symm⟩
  rw [sqV_re, Real.sqrt_sq ht.le]
  simp only [zeroX, sqP, sqQ, sqA, sqB]
  field_simp
  ring

theorem sqV_im_sub {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : ℝ) :
    (sqV ℓ μ).im - zeroY (√ℓ) μ = √ℓ * (-(sqA ℓ μ * sqB ℓ μ) / 4 - sqB ℓ μ ^ 2 / 8) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ ℓ = t ^ 2 :=
    ⟨√ℓ, Real.sqrt_pos.2 hℓ, (Real.sq_sqrt hℓ.le).symm⟩
  rw [sqV_im, Real.sqrt_sq ht.le]
  simp only [zeroY, sqP, sqQ, sqA, sqB]
  field_simp
  ring

theorem sq_bounds {ℓ μ : ℝ} (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ) (hμℓ : μ ≤ ℓ / 8) :
    0 ≤ sqA ℓ μ ∧ sqA ℓ μ ≤ 1 / 16 ∧ |sqB ℓ μ| ≤ sqA ℓ μ / 8 ∧
      |sqB ℓ μ| ≤ μ / (8 * ℓ ^ 2) ∧ ‖sqW ℓ μ‖ ≤ 2 * sqA ℓ μ ∧ 1 / 2 ≤ sqP ℓ μ - sqQ ℓ μ := by
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : 0 ≤ sqA ℓ μ := by unfold sqA; positivity
  have ha : sqA ℓ μ ≤ 1 / 16 := by
    unfold sqA; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb' : |sqB ℓ μ| = (μ - 1) / (8 * ℓ ^ 2) := by
    unfold sqB
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * ℓ ^ 2), abs_sub_comm,
      abs_of_nonneg (by linarith)]
  have hb2 : |sqB ℓ μ| ≤ μ / (8 * ℓ ^ 2) := by rw [hb']; gcongr; linarith
  have hb : |sqB ℓ μ| ≤ sqA ℓ μ / 8 := by
    rw [hb']; unfold sqA
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hw : ‖sqW ℓ μ‖ ≤ 2 * sqA ℓ μ := by
    unfold sqW
    calc ‖(sqA ℓ μ : ℂ) * I + sqB ℓ μ‖ ≤ ‖(sqA ℓ μ : ℂ) * I‖ + ‖(sqB ℓ μ : ℂ)‖ := norm_add_le _ _
      _ = sqA ℓ μ + |sqB ℓ μ| := by
          rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha0]
      _ ≤ 2 * sqA ℓ μ := by linarith
  refine ⟨ha0, ha, hb, hb2, hw, ?_⟩
  unfold sqP sqQ
  have := abs_le.1 hb
  nlinarith [sq_nonneg (sqB ℓ μ)]

theorem sq_rem {ℓ μ : ℝ} (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ) (hμℓ : μ ≤ ℓ / 8) :
    √ℓ * (sqA ℓ μ * |sqB ℓ μ| / 4 + sqB ℓ μ ^ 2 / 8) ≤ 2 * μ ^ 3 / √ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨ha0, -, -, hb2, -, -⟩ := sq_bounds hℓ hμ hμℓ
  have h0 : 0 < √ℓ := Real.sqrt_pos.2 hℓ0
  have h2 : √ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ0.le
  have h5 : √ℓ ^ 5 = ℓ ^ 2 * √ℓ := by rw [show √ℓ ^ 5 = (√ℓ ^ 2) ^ 2 * √ℓ by ring, h2]
  have e1 : sqA ℓ μ * |sqB ℓ μ| ≤ μ / (2 * ℓ) * (μ / (8 * ℓ ^ 2)) := by
    unfold sqA at ha0 ⊢; gcongr
  have e2 : sqB ℓ μ ^ 2 ≤ (μ / (8 * ℓ ^ 2)) ^ 2 := by rw [← sq_abs]; gcongr
  have e3 : μ / (2 * ℓ) * (μ / (8 * ℓ ^ 2)) / 4 + (μ / (8 * ℓ ^ 2)) ^ 2 / 8 ≤ μ ^ 2 / ℓ ^ 3 := by
    have e : μ / (2 * ℓ) * (μ / (8 * ℓ ^ 2)) / 4 + (μ / (8 * ℓ ^ 2)) ^ 2 / 8 =
        μ ^ 2 / (64 * ℓ ^ 3) + μ ^ 2 / (512 * ℓ ^ 4) := by field_simp; ring
    have f1 : μ ^ 2 / (64 * ℓ ^ 3) ≤ μ ^ 2 / (2 * ℓ ^ 3) := by
      apply div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity); nlinarith [pow_pos hℓ0 3]
    have f2 : μ ^ 2 / (512 * ℓ ^ 4) ≤ μ ^ 2 / (2 * ℓ ^ 3) := by
      apply div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity)
      nlinarith [pow_pos hℓ0 3]
    have f3 : μ ^ 2 / (2 * ℓ ^ 3) + μ ^ 2 / (2 * ℓ ^ 3) = μ ^ 2 / ℓ ^ 3 := by field_simp; ring
    linarith
  calc √ℓ * (sqA ℓ μ * |sqB ℓ μ| / 4 + sqB ℓ μ ^ 2 / 8) ≤ √ℓ * (μ ^ 2 / ℓ ^ 3) := by
        gcongr; linarith
    _ = μ ^ 2 / (ℓ ^ 2 * √ℓ) := by
        field_simp
        linear_combination Real.mul_self_sqrt hℓ0.le
    _ ≤ 2 * μ ^ 3 / (ℓ ^ 2 * √ℓ) := by
        gcongr; nlinarith [mul_nonneg (sq_nonneg μ) (sub_nonneg.2 hμ)]
    _ = 2 * μ ^ 3 / √ℓ ^ 5 := by rw [h5]

theorem sq_vdiff {v : ℂ} {ℓ μ B : ℝ} (hv : 0 < v.re) (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ)
    (hμℓ : μ ≤ ℓ / 8) (hB : 0 ≤ B)
    (h : ‖v ^ 2 - ((2 * ℓ : ℝ) : ℂ) * I + μ - (μ - 1) / (2 * (((2 * ℓ : ℝ) : ℂ) * I))‖ ≤
      B * μ ^ 2 / ℓ ^ 2) :
    ‖v - sqV ℓ μ‖ ≤ 2 * (B + 1) * μ ^ 3 / √ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨ha0, ha, -, -, hw, hPQ1⟩ := sq_bounds hℓ hμ hμℓ
  have h0 : 0 < √ℓ := Real.sqrt_pos.2 hℓ0
  have h2 : √ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ0.le
  have hdiff : v ^ 2 - sqV ℓ μ ^ 2 =
      (v ^ 2 - ((2 * ℓ : ℝ) : ℂ) * I + μ - (μ - 1) / (2 * (((2 * ℓ : ℝ) : ℂ) * I))) +
        ((2 * ℓ : ℝ) : ℂ) * I * (sqW ℓ μ ^ 3 / 8 - sqW ℓ μ ^ 4 / 64) := by
    rw [sqV_sq hℓ0]
    linear_combination (-1 : ℂ) * sq_s0w hℓ0 μ
  have hw3 : ‖((2 * ℓ : ℝ) : ℂ) * I * (sqW ℓ μ ^ 3 / 8 - sqW ℓ μ ^ 4 / 64)‖ ≤ μ ^ 3 / ℓ ^ 2 := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 : ‖sqW ℓ μ ^ 3 / 8 - sqW ℓ μ ^ 4 / 64‖ ≤
        (2 * sqA ℓ μ) ^ 3 / 8 + (2 * sqA ℓ μ) ^ 4 / 64 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]
      gcongr
    have h4 : sqA ℓ μ ^ 4 ≤ sqA ℓ μ ^ 3 * (1 / 16) := by
      calc sqA ℓ μ ^ 4 = sqA ℓ μ ^ 3 * sqA ℓ μ := by ring
        _ ≤ sqA ℓ μ ^ 3 * (1 / 16) := mul_le_mul_of_nonneg_left ha (pow_nonneg ha0 3)
    have hh2 : (2 * sqA ℓ μ) ^ 3 / 8 + (2 * sqA ℓ μ) ^ 4 / 64 ≤ 2 * sqA ℓ μ ^ 3 := by
      have e : (2 * sqA ℓ μ) ^ 3 / 8 + (2 * sqA ℓ μ) ^ 4 / 64 = sqA ℓ μ ^ 3 + sqA ℓ μ ^ 4 / 4 := by
        ring
      rw [e]; nlinarith [pow_nonneg ha0 3]
    calc 2 * ℓ * ‖sqW ℓ μ ^ 3 / 8 - sqW ℓ μ ^ 4 / 64‖ ≤ 2 * ℓ * (2 * sqA ℓ μ ^ 3) := by
          gcongr; linarith
      _ = μ ^ 3 / (2 * ℓ ^ 2) := by unfold sqA; field_simp
      _ ≤ μ ^ 3 / ℓ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hℓ0 2, pow_pos (by linarith : (0 : ℝ) < μ) 3]
  have hsq : ‖v ^ 2 - sqV ℓ μ ^ 2‖ ≤ (B + 1) * μ ^ 3 / ℓ ^ 2 := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have : B * μ ^ 2 / ℓ ^ 2 ≤ B * μ ^ 3 / ℓ ^ 2 := by
      gcongr; nlinarith [mul_nonneg (sq_nonneg μ) (sub_nonneg.2 hμ)]
    calc _ ≤ B * μ ^ 2 / ℓ ^ 2 + μ ^ 3 / ℓ ^ 2 := add_le_add h hw3
      _ ≤ (B + 1) * μ ^ 3 / ℓ ^ 2 := by rw [add_mul, one_mul, add_div]; linarith
  have hsum : √ℓ / 2 ≤ ‖v + sqV ℓ μ‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, sqV_re]; nlinarith
  have hpos : 0 < ‖v + sqV ℓ μ‖ := by linarith
  have e : v ^ 2 - sqV ℓ μ ^ 2 = (v - sqV ℓ μ) * (v + sqV ℓ μ) := by ring
  rw [e, norm_mul] at hsq
  have h5 : √ℓ ^ 5 = ℓ ^ 2 * √ℓ := by rw [show √ℓ ^ 5 = (√ℓ ^ 2) ^ 2 * √ℓ by ring, h2]
  rw [h5, le_div_iff₀ (by positivity)]
  calc ‖v - sqV ℓ μ‖ * (ℓ ^ 2 * √ℓ) =
      (‖v - sqV ℓ μ‖ * ‖v + sqV ℓ μ‖) * ℓ ^ 2 * (√ℓ / ‖v + sqV ℓ μ‖) := by field_simp
    _ ≤ (B + 1) * μ ^ 3 / ℓ ^ 2 * ℓ ^ 2 * 2 := by
        gcongr
        rw [div_le_iff₀ hpos]; linarith
    _ = 2 * (B + 1) * μ ^ 3 := by field_simp

/-- **From `v²` to `v`**: if `ℜv > 0`, `ℓ ≥ 24`, `1 ≤ μ ≤ ℓ/8` and
`|v² − 2iℓ + μ − (μ − 1)/(4iℓ)| ≤ Bμ²/ℓ²`, then `ℜv` and `ℑv` are within `(4B + 4)μ³/λ⁵` of the
three-term expansions, `λ = √ℓ`. -/
theorem sqrt_asymp {v : ℂ} {ℓ μ B : ℝ} (hv : 0 < v.re) (hℓ : 24 ≤ ℓ) (hμ : 1 ≤ μ)
    (hμℓ : μ ≤ ℓ / 8) (hB : 0 ≤ B)
    (h : ‖v ^ 2 - ((2 * ℓ : ℝ) : ℂ) * I + μ - (μ - 1) / (2 * (((2 * ℓ : ℝ) : ℂ) * I))‖ ≤
      B * μ ^ 2 / ℓ ^ 2) :
    |v.re - zeroX (√ℓ) μ| ≤ (4 * B + 4) * μ ^ 3 / √ℓ ^ 5 ∧
      |v.im - zeroY (√ℓ) μ| ≤ (4 * B + 4) * μ ^ 3 / √ℓ ^ 5 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hvv := sq_vdiff hv hℓ hμ hμℓ hB h
  have hrem := sq_rem hℓ hμ hμℓ
  obtain ⟨ha0, -, -, -, -, -⟩ := sq_bounds hℓ hμ hμℓ
  have h0 : 0 < √ℓ := Real.sqrt_pos.2 hℓ0
  have hfin : 2 * (B + 1) * μ ^ 3 / √ℓ ^ 5 + 2 * μ ^ 3 / √ℓ ^ 5 ≤
      (4 * B + 4) * μ ^ 3 / √ℓ ^ 5 := by
    rw [← add_div]; gcongr; nlinarith [pow_pos (by linarith : (0 : ℝ) < μ) 3]
  constructor
  · calc |v.re - zeroX (√ℓ) μ| ≤ |v.re - (sqV ℓ μ).re| + |(sqV ℓ μ).re - zeroX (√ℓ) μ| :=
          abs_sub_le _ _ _
      _ ≤ ‖v - sqV ℓ μ‖ + √ℓ * (sqA ℓ μ * |sqB ℓ μ| / 4 + sqB ℓ μ ^ 2 / 8) := by
          gcongr
          · rw [← sub_re]; exact abs_re_le_norm _
          · rw [sqV_re_sub hℓ0, abs_mul, abs_of_pos h0]
            gcongr
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_div, abs_div, abs_mul, abs_of_nonneg ha0,
              abs_of_nonneg (sq_nonneg (sqB ℓ μ))]
            norm_num
      _ ≤ _ := (add_le_add hvv hrem).trans hfin
  · calc |v.im - zeroY (√ℓ) μ| ≤ |v.im - (sqV ℓ μ).im| + |(sqV ℓ μ).im - zeroY (√ℓ) μ| :=
          abs_sub_le _ _ _
      _ ≤ ‖v - sqV ℓ μ‖ + √ℓ * (sqA ℓ μ * |sqB ℓ μ| / 4 + sqB ℓ μ ^ 2 / 8) := by
          gcongr
          · rw [← sub_im]; exact abs_im_le_norm _
          · rw [sqV_im_sub hℓ0, abs_mul, abs_of_pos h0]
            gcongr
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_div, abs_div, abs_neg, abs_mul, abs_of_nonneg ha0,
              abs_of_nonneg (sq_nonneg (sqB ℓ μ))]
            norm_num
      _ ≤ _ := (add_le_add hvv hrem).trans hfin

end Azurite.DLMF
