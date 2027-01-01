/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Generic

@[expose] public section

/-!
# §7.13(iii): the right edge of the counting square for the Fresnel integrals

On `z = X + iy` with `X² = 4N + 1` (for `C`) or `X² = 4N + 2` (for `S`), 7.5.3–7.5.4 become
`½ + f(z) cos(a − ib) − g(z) sin(a − ib)`, `a = πy²/2`, `b = πXy`. Here `f = (1 + ε_f)/(πz)` and
`g = (1 + ε_g)/(π²z³)`, with `|ε_f|, |ε_g| ≤ K/|z|⁴` (7.12.2–7.12.3).
- **Near `y = 0`** (`y ≤ y_s = 2 ln X/(πX)`): the real part is positive.
- **Beyond** (`y ≥ y_s`): `|f cos(a − ib)| ≥ 4`, and the phase follows `cos(a − ib) ≈ e^{b + ia}/2`.

This gives the phase of `(½ + f cos − g sin)/z^m` along the edge (`fresnel_right_phase`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `ε_f` with `f(z) = (1 + ε_f(z))/(πz)`. -/
noncomputable def epsF (z : ℂ) : ℂ := fresnelAuxF z * (π * z) - 1
/-- `ε_g` with `g(z) = (1 + ε_g(z))/(π²z³)`. -/
noncomputable def epsG (z : ℂ) : ℂ := fresnelAuxG z * (π ^ 2 * z ^ 3) - 1

theorem fresnelAuxF_eq_eps {z : ℂ} (hz : z ≠ 0) : fresnelAuxF z = (1 + epsF z) / (π * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [epsF]; field_simp; ring

theorem fresnelAuxG_eq_eps {z : ℂ} (hz : z ≠ 0) :
    fresnelAuxG z = (1 + epsG z) / (π ^ 2 * z ^ 3) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [epsG]; field_simp; ring

/-- `|ε_f|, |ε_g| ≤ K/|z|⁴` in `|ph z| ≤ π/4`. -/
theorem norm_eps_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 4 →
    ‖epsF z‖ ≤ K / ‖z‖ ^ 4 ∧ ‖epsG z‖ ≤ K / ‖z‖ ^ 4 := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁⟩ := dlmf_7_12_2 1 (δ := π / 4) (by positivity) (by linarith)
  obtain ⟨C₂, hC₂⟩ := dlmf_7_12_3 1 (δ := π / 4) (by positivity) (by linarith)
  refine ⟨π * |C₁| + π ^ 2 * |C₂|, by positivity, fun z hz harg => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have harg' : |arg z| ≤ π / 2 - π / 4 := by linarith
  have h1 := hC₁ z hz harg'
  have h2 := hC₂ z hz harg'
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have eF : epsF z = (fresnelAuxF z - fresnelFAsymp 1 z) * (π * z) := by
    rw [epsF, fresnelFAsymp]; simp; field_simp
  have eG : epsG z = (fresnelAuxG z - fresnelGAsymp 1 z) * (π ^ 2 * z ^ 3) := by
    rw [epsG, fresnelGAsymp]; simp; field_simp
  constructor
  · rw [eF, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    calc ‖fresnelAuxF z - fresnelFAsymp 1 z‖ * (π * ‖z‖) ≤ C₁ / ‖z‖ ^ (4 * 1 + 1) * (π * ‖z‖) := by
          gcongr
      _ = π * C₁ / ‖z‖ ^ 4 := by field_simp
      _ ≤ _ := by gcongr; nlinarith [le_abs_self C₁, abs_nonneg C₂, sq_nonneg π]
  · rw [eG, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hπ]
    calc ‖fresnelAuxG z - fresnelGAsymp 1 z‖ * (π ^ 2 * ‖z‖ ^ 3) ≤
          C₂ / ‖z‖ ^ (4 * 1 + 3) * (π ^ 2 * ‖z‖ ^ 3) := by gcongr
      _ = π ^ 2 * C₂ / ‖z‖ ^ 4 := by field_simp
      _ ≤ _ := by gcongr; nlinarith [le_abs_self C₂, abs_nonneg C₁, sq_nonneg π]

/-- On the right edge with `X² ≡ 1 (mod 4)`: `C(X + iy) = ½ + f cos(a − ib) − g sin(a − ib)`. -/
theorem fresnelC_right {X y : ℝ} {N : ℕ} (hN : X ^ 2 = 4 * N + 1) :
    fresnelC ((X : ℂ) + y * I) = 1 / 2 +
      fresnelAuxF ((X : ℂ) + y * I) * Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I) -
      fresnelAuxG ((X : ℂ) + y * I) * Complex.sin ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I) := by
  have hX2 : ((X : ℂ)) ^ 2 = 4 * N + 1 := by exact_mod_cast hN
  have e : π / 2 * ((X : ℂ) + y * I) ^ 2 =
      ((((π * y ^ 2 / 2 : ℝ) : ℂ) - ((π * X * y : ℝ) : ℂ) * I) * (-1) + π / 2) +
        (N : ℂ) * (2 * π) := by
    push_cast
    linear_combination (π / 2 : ℂ) * hX2 + (π / 2 * y ^ 2 : ℂ) * I_sq
  rw [dlmf_7_5_3, e, Complex.sin_add_nat_mul_two_pi, Complex.cos_add_nat_mul_two_pi,
    Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two, mul_neg_one, Complex.cos_neg,
    Complex.sin_neg]
  ring

/-- On the right edge with `X² ≡ 2 (mod 4)`: `S(X + iy) = ½ + f cos(a − ib) − g sin(a − ib)`. -/
theorem fresnelS_right {X y : ℝ} {N : ℕ} (hN : X ^ 2 = 4 * N + 2) :
    fresnelS ((X : ℂ) + y * I) = 1 / 2 +
      fresnelAuxF ((X : ℂ) + y * I) * Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I) -
      fresnelAuxG ((X : ℂ) + y * I) * Complex.sin ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I) := by
  have hX2 : ((X : ℂ)) ^ 2 = 4 * N + 2 := by exact_mod_cast hN
  have e : π / 2 * ((X : ℂ) + y * I) ^ 2 =
      ((((π * y ^ 2 / 2 : ℝ) : ℂ) - ((π * X * y : ℝ) : ℂ) * I) * (-1) + π) +
        (N : ℂ) * (2 * π) := by
    push_cast
    linear_combination (π / 2 : ℂ) * hX2 + (π / 2 * y ^ 2 : ℂ) * I_sq
  rw [dlmf_7_5_4, e, Complex.sin_add_nat_mul_two_pi, Complex.cos_add_nat_mul_two_pi,
    Complex.sin_add_pi, Complex.cos_add_pi, mul_neg_one, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The common right-edge expression `½ + f(z) cos(a − ib) − g(z) sin(a − ib)`, `z = X + iy`. -/
noncomputable def fresH (X y : ℝ) : ℂ :=
  1 / 2 + fresnelAuxF ((X : ℂ) + y * I) * Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I) -
    fresnelAuxG ((X : ℂ) + y * I) * Complex.sin ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I)

/-- `cos(a − ib) = cos a cosh b + i sin a sinh b`. -/
theorem cos_sub_mul_I (a b : ℝ) :
    Complex.cos ((a : ℂ) - (b : ℂ) * I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) + ((Real.sin a * Real.sinh b : ℝ) : ℂ) * I := by
  rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_cosh, ← ofReal_sinh]
  push_cast; ring

/-- `cos(a − ib) = (e^b/2) e^{ia} (1 + e^{−2b − 2ia})`. -/
theorem cos_sub_mul_I_exp (a b : ℝ) :
    Complex.cos ((a : ℂ) - (b : ℂ) * I) =
      ((Real.exp b / 2 : ℝ) : ℂ) * cexp ((a : ℂ) * I) *
        (1 + cexp (-(2 * b : ℝ) - ((2 * a : ℝ) : ℂ) * I)) := by
  have h := Complex.two_cos ((a : ℂ) - (b : ℂ) * I)
  have e1 : ((a : ℂ) - (b : ℂ) * I) * I = (a : ℂ) * I + b := by linear_combination (-(b : ℂ)) * I_sq
  have e2 : -((a : ℂ) - (b : ℂ) * I) * I = -(a : ℂ) * I - b := by linear_combination (b : ℂ) * I_sq
  rw [e1, e2] at h
  have h3 : cexp ((a : ℂ) * I + b) = ((Real.exp b : ℝ) : ℂ) * cexp ((a : ℂ) * I) := by
    rw [Complex.exp_add, ofReal_exp]; ring
  have h4 : cexp (-(a : ℂ) * I - b) = ((Real.exp b : ℝ) : ℂ) * cexp ((a : ℂ) * I) *
      cexp (-(2 * b : ℝ) - ((2 * a : ℝ) : ℂ) * I) := by
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h3, h4] at h
  rw [show ((Real.exp b / 2 : ℝ) : ℂ) = ((Real.exp b : ℝ) : ℂ) / 2 by push_cast; ring]
  linear_combination h / 2

/-- `sin(a − ib) = −i (e^b/2) e^{ia} (1 − e^{−2b − 2ia})`. -/
theorem sin_sub_mul_I_exp (a b : ℝ) :
    Complex.sin ((a : ℂ) - (b : ℂ) * I) =
      -I * (((Real.exp b / 2 : ℝ) : ℂ) * cexp ((a : ℂ) * I) *
        (1 - cexp (-(2 * b : ℝ) - ((2 * a : ℝ) : ℂ) * I))) := by
  have h := Complex.two_sin ((a : ℂ) - (b : ℂ) * I)
  have e1 : ((a : ℂ) - (b : ℂ) * I) * I = (a : ℂ) * I + b := by linear_combination (-(b : ℂ)) * I_sq
  have e2 : -((a : ℂ) - (b : ℂ) * I) * I = -(a : ℂ) * I - b := by linear_combination (b : ℂ) * I_sq
  rw [e1, e2] at h
  have h3 : cexp ((a : ℂ) * I + b) = ((Real.exp b : ℝ) : ℂ) * cexp ((a : ℂ) * I) := by
    rw [Complex.exp_add, ofReal_exp]; ring
  have h4 : cexp (-(a : ℂ) * I - b) = ((Real.exp b : ℝ) : ℂ) * cexp ((a : ℂ) * I) *
      cexp (-(2 * b : ℝ) - ((2 * a : ℝ) : ℂ) * I) := by
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h3, h4] at h
  rw [show ((Real.exp b / 2 : ℝ) : ℂ) = ((Real.exp b : ℝ) : ℂ) / 2 by push_cast; ring]
  linear_combination h / 2

theorem abs_arg_le_pi_div_four_of {z : ℂ} (hz : |z.im| ≤ z.re) : |arg z| ≤ π / 4 := by
  have hπ := Real.pi_pos
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [arg_zero, abs_zero]; positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre : 0 ≤ z.re := (abs_nonneg _).trans hz
  have hlt : |arg z| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 hre
  by_contra h
  push Not at h
  have hs : |Real.sin (arg z)| ≤ Real.cos (arg z) := by
    rw [sin_arg, cos_arg hz0, abs_div, abs_norm]
    exact div_le_div_of_nonneg_right hz hn.le
  have habs : Real.sin |arg z| = |Real.sin (arg z)| := by
    rcases abs_cases (arg z) with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_le.1 hlt]))]
    · rw [e, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le
        (by linarith [abs_le.1 hlt]))]
  rw [← habs, ← Real.cos_abs] at hs
  have h1 : Real.sin (π / 4) < Real.sin |arg z| :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hlt h
  have h2 : Real.cos |arg z| < Real.cos (π / 4) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) hlt h
  rw [Real.sin_pi_div_four] at h1
  rw [Real.cos_pi_div_four] at h2
  linarith

theorem arg_right_le {X y : ℝ} (hy : y ∈ Icc 0 X) : |arg ((X : ℂ) + y * I)| ≤ π / 4 :=
  abs_arg_le_pi_div_four_of (by simp [abs_of_nonneg hy.1, hy.2])

/-- The hypotheses on the side `X` of a Fresnel counting square. -/
structure FresSide (X : ℝ) : Prop where
  big : 200 ≤ X
  eps : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π / 4 → X ≤ ‖z‖ → ‖epsF z‖ ≤ 1 / 16 ∧ ‖epsG z‖ ≤ 1 / 16

namespace FresSide

variable {X : ℝ} (hS : FresSide X)
include hS

theorem pos : 0 < X := by linarith [hS.big]

theorem log_le : Real.log X ≤ 2 * √X := by
  have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hS.pos)
  rw [Real.log_sqrt hS.pos.le] at this; linarith

theorem ys_nonneg : 0 ≤ 2 * Real.log X / (π * X) :=
  div_nonneg (by have := Real.log_nonneg (by linarith [hS.big] : (1 : ℝ) ≤ X); linarith)
    (mul_nonneg Real.pi_pos.le hS.pos.le)

theorem ys_le_small : 2 * Real.log X / (π * X) ≤ 1 / 8 := by
  have h1 := hS.log_le
  have hπ := Real.pi_gt_three
  have hs : 14 ≤ √X := by
    rw [show (14 : ℝ) = √196 by
      rw [show (196 : ℝ) = 14 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [hS.big])
  have hsq : √X * √X = X := Real.mul_self_sqrt hS.pos.le
  rw [div_le_iff₀ (by have := hS.pos; positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg X)]

theorem ys_div_X : 2 * Real.log X / (π * X) ≤ X / 64 := by
  have := hS.ys_le_small; have := hS.big; linarith

theorem a_small : π * (2 * Real.log X / (π * X)) ^ 2 / 2 ≤ 1 / 16 := by
  have h1 := hS.ys_le_small
  have h0 := hS.ys_nonneg
  have hπ := Real.pi_lt_four
  have : (2 * Real.log X / (π * X)) ^ 2 ≤ 1 / 64 := by nlinarith
  nlinarith

theorem exp_ys : Real.exp (π * X * (2 * Real.log X / (π * X))) = X ^ 2 := by
  have hπ := Real.pi_pos
  have hX := hS.pos
  rw [show π * X * (2 * Real.log X / (π * X)) = 2 * Real.log X by field_simp,
    show 2 * Real.log X = Real.log (X ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

theorem eps_right {y : ℝ} (hy : y ∈ Icc 0 X) :
    ‖epsF ((X : ℂ) + y * I)‖ ≤ 1 / 16 ∧ ‖epsG ((X : ℂ) + y * I)‖ ≤ 1 / 16 :=
  hS.eps _ (right_mem_slitPlane hS.pos |> slitPlane_ne_zero) (arg_right_le hy) norm_right_ge

end FresSide

/-- `sin(a − ib) = sin a cosh b − i cos a sinh b`. -/
theorem sin_sub_mul_I (a b : ℝ) :
    Complex.sin ((a : ℂ) - (b : ℂ) * I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) - ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
  rw [Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_cosh, ← ofReal_sinh]
  push_cast; ring

theorem norm_sin_sub_mul_I_le (a b : ℝ) (hb : 0 ≤ b) :
    ‖Complex.sin ((a : ℂ) - (b : ℂ) * I)‖ ≤ Real.exp b := by
  rw [sin_sub_mul_I]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.cosh_pos b),
    abs_of_nonneg (Real.sinh_nonneg_iff.2 hb), ← Real.cosh_add_sinh]
  have h1 := Real.abs_sin_le_one a
  have h2 := Real.abs_cos_le_one a
  have h3 := Real.cosh_pos b
  have h4 := Real.sinh_nonneg_iff.2 hb
  nlinarith

namespace FresSide

variable {X : ℝ} (hS : FresSide X)
include hS

/-- **Region I** of the right edge (`0 ≤ y ≤ y_s`): `ℜ(½ + f cos(a − ib) − g sin(a − ib)) > 0`. -/
theorem regionI {y : ℝ} (hy0 : 0 ≤ y) (hys : y ≤ 2 * Real.log X / (π * X)) :
    0 < (fresH X y).re := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  have hyX : y ∈ Icc 0 X := ⟨hy0, hys.trans (by linarith [hS.ys_div_X])⟩
  set z : ℂ := (X : ℂ) + y * I with hz
  have hz0 : z ≠ 0 := right_mem_slitPlane hX |> slitPlane_ne_zero
  obtain ⟨hεf, hεg⟩ := hS.eps_right hyX
  set a := π * y ^ 2 / 2
  set b := π * X * y
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 16 := by
    have := hS.a_small
    have : a ≤ π * (2 * Real.log X / (π * X)) ^ 2 / 2 := by
      simp only [a]; gcongr
    linarith
  have hb0 : 0 ≤ b := by positivity
  have heb : Real.exp b ≤ X ^ 2 := by
    rw [← hS.exp_ys]; exact Real.exp_le_exp.2 (by simp only [b]; gcongr)
  have hπ3 := Real.pi_gt_three
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : |Real.sin a| ≤ a := by
    have h1 : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
    rw [abs_of_nonneg h1]
    exact Real.sin_le ha0
  have hcos' : 15 / 16 ≤ Real.cos a := by
    have := Real.one_sub_sq_div_two_le_cos (x := a); nlinarith
  set t : ℝ := Real.sin a * Real.sinh b / (Real.cos a * Real.cosh b)
  have ht : |t| ≤ 1 / 8 := by
    simp only [t]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hcos, abs_of_pos (Real.cosh_pos b),
      abs_of_nonneg (Real.sinh_nonneg_iff.2 hb0), div_le_iff₀ (by positivity)]
    have h1 : Real.sinh b ≤ Real.cosh b := by
      have := Real.cosh_sq b; nlinarith [Real.cosh_pos b, Real.sinh_nonneg_iff.2 hb0]
    have := Real.cosh_pos b
    nlinarith [abs_nonneg (Real.sin a), Real.sinh_nonneg_iff.2 hb0]
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hX0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX.ne'
  have hden : ((X ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hzz : z * ((X : ℂ) - y * I) = ((X ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    rw [hz]; push_cast; linear_combination (-(y : ℂ) ^ 2) * I_sq
  have h1 : (1 : ℂ) / z = ((X / (X ^ 2 + y ^ 2) : ℝ) : ℂ) * (1 + ((-(y / X) : ℝ) : ℂ) * I) := by
    have e : ((X / (X ^ 2 + y ^ 2) : ℝ) : ℂ) * (1 + ((-(y / X) : ℝ) : ℂ) * I) =
        ((X : ℂ) - y * I) / ((X ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      push_cast at hden ⊢; field_simp; ring
    rw [e, div_eq_div_iff hz0 hden]
    linear_combination -hzz
  have h2 : Complex.cos ((a : ℝ) - (b : ℝ) * I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) * (1 + (t : ℂ) * I) := by
    rw [cos_sub_mul_I]
    have hca : Real.cos a * Real.cosh b ≠ 0 := (mul_pos hcos (Real.cosh_pos b)).ne'
    simp only [t]
    push_cast
    have hca1 : Complex.cos (a : ℂ) ≠ 0 := by
      rw [← ofReal_cos]; exact_mod_cast hcos.ne'
    have hca2 : Complex.cosh (b : ℂ) ≠ 0 := by
      rw [← ofReal_cosh]; exact_mod_cast (Real.cosh_pos b).ne'
    field_simp
  set R : ℝ := X * Real.cos a * Real.cosh b / (π * (X ^ 2 + y ^ 2))
  have hR : 0 < R := by have := Real.cosh_pos b; positivity
  have hfc : fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I) =
      (R : ℂ) * ((1 + epsF z) * (1 + ((-(y / X) : ℝ) : ℂ) * I) * (1 + (t : ℂ) * I)) := by
    rw [fresnelAuxF_eq_eps hz0, h2, show (1 + epsF z) / (π * z) = (1 + epsF z) / π * (1 / z) by
      field_simp, h1]
    simp only [R]
    push_cast
    field_simp
  have hre1 : 0 < (fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I)).re := by
    rw [hfc, re_ofReal_mul]
    refine mul_pos hR (re_prod_three_pos (by linarith) ?_ ?_)
    · rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hy0 hX.le), div_le_iff₀ hX]
      linarith [hS.ys_div_X, hS.ys_le_small]
    · rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hgs : ‖fresnelAuxG z * Complex.sin ((a : ℝ) - (b : ℝ) * I)‖ ≤ 1 / 4 := by
    rw [fresnelAuxG_eq_eps hz0, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), norm_pow]
    have hn : X ≤ ‖z‖ := norm_right_ge
    have h1 : ‖1 + epsG z‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
    have h2 := norm_sin_sub_mul_I_le a b hb0
    calc ‖1 + epsG z‖ / (π ^ 2 * ‖z‖ ^ 3) * ‖Complex.sin ((a : ℝ) - (b : ℝ) * I)‖
        ≤ 2 / (π ^ 2 * X ^ 3) * X ^ 2 := by gcongr; exact h2.trans heb
      _ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have h8 : 0 < π ^ 2 * X - 8 := by nlinarith [Real.pi_gt_three, hS.big]
          nlinarith [mul_pos (pow_pos hX 2) h8]
  have : fresH X y = 1 / 2 + fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I) -
      fresnelAuxG z * Complex.sin ((a : ℝ) - (b : ℝ) * I) := rfl
  rw [this, sub_re, add_re]
  have := (re_le_norm _).trans hgs
  have h12 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  linarith

/-- **Region II** of the right edge (`y_s ≤ y ≤ X`): with `F₁ = f cos(a − ib)`, `|F₁| ≥ 4`,
`|(½ − g sin(a − ib))/F₁| ≤ 1/4`, and the phase of `F₁` is `−ph z + ph(1 + ε_f) + a + ph(1 + ρ)`,
`ρ = e^{−2b − 2ia}`, `|ρ| ≤ 1/16`. -/
theorem regionII {y : ℝ} (hys : 2 * Real.log X / (π * X) ≤ y) (hyX : y ≤ X) :
    4 ≤ ‖fresnelAuxF ((X : ℂ) + y * I) *
        Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I)‖ ∧
      ‖(1 / 2 - fresnelAuxG ((X : ℂ) + y * I) *
          Complex.sin ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I)) /
        (fresnelAuxF ((X : ℂ) + y * I) *
          Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I))‖ ≤ 1 / 4 ∧
      ‖cexp (-((2 * (π * X * y) : ℝ) : ℂ) - ((2 * (π * y ^ 2 / 2) : ℝ) : ℂ) * I)‖ ≤ 1 / 16 ∧
      HasPhase (fresnelAuxF ((X : ℂ) + y * I) *
          Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I))
        ((-arg ((X : ℂ) + y * I) + arg (1 + epsF ((X : ℂ) + y * I))) +
          (π * y ^ 2 / 2 + arg (1 + cexp (-((2 * (π * X * y) : ℝ) : ℂ) -
            ((2 * (π * y ^ 2 / 2) : ℝ) : ℂ) * I)))) := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  have hy0 : 0 ≤ y := hS.ys_nonneg.trans hys
  have hyI : y ∈ Icc 0 X := ⟨hy0, hyX⟩
  set z : ℂ := (X : ℂ) + y * I with hz
  have hz0 : z ≠ 0 := right_mem_slitPlane hX |> slitPlane_ne_zero
  obtain ⟨hεf, hεg⟩ := hS.eps_right hyI
  set a := π * y ^ 2 / 2
  set b := π * X * y
  have heb : X ^ 2 ≤ Real.exp b := by
    rw [← hS.exp_ys]; exact Real.exp_le_exp.2 (by simp only [b]; gcongr)
  set ρ : ℂ := cexp (-((2 * b : ℝ) : ℂ) - ((2 * a : ℝ) : ℂ) * I)
  have hρ : ‖ρ‖ ≤ 1 / 16 := by
    simp only [ρ]
    rw [Complex.norm_exp]
    simp only [sub_re, neg_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_zero]
    have h1 : Real.exp (-(2 * b)) = (Real.exp b)⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h1]
    have : (Real.exp b)⁻¹ ≤ 1 / X ^ 2 := by
      rw [inv_le_comm₀ (Real.exp_pos b) (by positivity)]; simpa using heb
    have h2 : 1 / X ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hS.big]
    have h3 : 0 ≤ (Real.exp b)⁻¹ := (inv_pos.2 (Real.exp_pos b)).le
    nlinarith
  have hc1 := cos_sub_mul_I_exp a b
  have hs1 := sin_sub_mul_I_exp a b
  have hnz : X ≤ ‖z‖ := norm_right_ge
  have hnz' : ‖z‖ ≤ 2 * X := norm_right_le hyI
  have h1ρ : 15 / 16 ≤ ‖1 + ρ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ρ); rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h1ρ' : ‖1 - ρ‖ ≤ 17 / 16 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have h1f : 15 / 16 ≤ ‖1 + epsF z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-epsF z); rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h1g : ‖1 + epsG z‖ ≤ 17 / 16 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  have hnc : ‖Complex.cos ((a : ℝ) - (b : ℝ) * I)‖ = Real.exp b / 2 * ‖1 + ρ‖ := by
    rw [hc1, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hns : ‖Complex.sin ((a : ℝ) - (b : ℝ) * I)‖ = Real.exp b / 2 * ‖1 - ρ‖ := by
    rw [hs1, norm_mul, norm_neg, norm_I, one_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnf : ‖fresnelAuxF z‖ = ‖1 + epsF z‖ / (π * ‖z‖) := by
    rw [fresnelAuxF_eq_eps hz0, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hπ]
  have hng : ‖fresnelAuxG z‖ = ‖1 + epsG z‖ / (π ^ 2 * ‖z‖ ^ 3) := by
    rw [fresnelAuxG_eq_eps hz0, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hπ]
  have heb0 : 0 < Real.exp b := Real.exp_pos b
  -- `|F₁|` from below
  have hF1 : (15 / 16) ^ 2 * Real.exp b / (4 * π * X) ≤
      ‖fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I)‖ := by
    rw [norm_mul, hnf, hnc]
    calc (15 / 16) ^ 2 * Real.exp b / (4 * π * X) =
        (15 / 16) / (π * (2 * X)) * (Real.exp b / 2 * (15 / 16)) := by field_simp; ring
      _ ≤ ‖1 + epsF z‖ / (π * ‖z‖) * (Real.exp b / 2 * ‖1 + ρ‖) := by gcongr
  have hF14 : 4 ≤ ‖fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I)‖ := by
    refine le_trans ?_ hF1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hS.big, Real.pi_lt_four]
  refine ⟨hF14, ?_, hρ, ?_⟩
  · have hF0 : 0 < ‖fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I)‖ := by linarith
    rw [norm_div, div_le_iff₀ hF0]
    have hgs : ‖fresnelAuxG z * Complex.sin ((a : ℝ) - (b : ℝ) * I)‖ ≤
        (17 / 16) ^ 2 * Real.exp b / (2 * π ^ 2 * X ^ 3) := by
      rw [norm_mul, hng, hns]
      calc ‖1 + epsG z‖ / (π ^ 2 * ‖z‖ ^ 3) * (Real.exp b / 2 * ‖1 - ρ‖) ≤
          (17 / 16) / (π ^ 2 * X ^ 3) * (Real.exp b / 2 * (17 / 16)) := by gcongr
        _ = _ := by field_simp
    have hcmp : (17 / 16) ^ 2 * Real.exp b / (2 * π ^ 2 * X ^ 3) ≤
        1 / 8 * ((15 / 16) ^ 2 * Real.exp b / (4 * π * X)) := by
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) < π * X := by positivity
      field_simp
      nlinarith [hS.big, Real.pi_gt_three, pow_pos hX 2, mul_pos heb0 (pow_pos hX 2)]
    calc ‖(1 / 2 : ℂ) - fresnelAuxG z * Complex.sin ((a : ℝ) - (b : ℝ) * I)‖ ≤
        1 / 2 + ‖fresnelAuxG z * Complex.sin ((a : ℝ) - (b : ℝ) * I)‖ := by
          refine (norm_sub_le _ _).trans ?_; norm_num
      _ ≤ 1 / 4 * ‖fresnelAuxF z * Complex.cos ((a : ℝ) - (b : ℝ) * I)‖ := by linarith
  · rw [fresnelAuxF_eq_eps hz0, hc1, div_eq_mul_inv]
    have h := (((hasPhase_arg (1 + epsF z)).mul
      (((hasPhase_arg z).mul_ofReal_pos hπ).inv)).mul
        ((((hasPhase_exp ((a : ℂ) * I)).mul_ofReal_pos (by positivity :
          (0 : ℝ) < Real.exp b / 2))).mul (hasPhase_arg (1 + ρ))))
    refine h.congr ?_
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    ring

end FresSide

theorem HasPhase.pow {z : ℂ} {α : ℝ} (h : HasPhase z α) (m : ℕ) : HasPhase (z ^ m) (m * α) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (hasPhase_ofReal_pos one_pos).congr rfl |> fun h' => by simpa using h'
  | succ m ih =>
    rw [pow_succ]
    exact (ih.mul h).congr (by push_cast; ring)

theorem continuous_epsF : Continuous epsF := by
  unfold epsF
  exact (differentiable_fresnelAuxF.continuous.mul (by fun_prop)).sub continuous_const

theorem continuous_fresH (X : ℝ) : Continuous (fresH X) := by
  unfold fresH
  have := differentiable_fresnelAuxF.continuous
  have := differentiable_fresnelAuxG.continuous
  fun_prop

namespace FresSide

variable {X : ℝ} (hS : FresSide X)
include hS

/-- **The phase on the right edge** of `(½ + f cos(a − ib) − g sin(a − ib))/z^m`, `z = X + iy`. -/
theorem right_phase (m : ℕ) : ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 X) ∧
    (∀ y ∈ Icc 0 X, fresH X y / ((X : ℂ) + y * I) ^ m ≠ 0 ∧
      HasPhase (fresH X y / ((X : ℂ) + y * I) ^ m) (θ y)) ∧
    θ 0 = 0 ∧ |θ X - (π * X ^ 2 / 2 - (m + 1) * (π / 4))| ≤ π / 2 := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  set ys := 2 * Real.log X / (π * X) with hys_def
  have hys0 : 0 ≤ ys := hS.ys_nonneg
  have hysX : ys < X := by linarith [hS.ys_div_X, hS.big]
  set zf : ℝ → ℂ := fun y => (X : ℂ) + y * I
  have hzf0 : ∀ y, zf y ≠ 0 := fun y => right_mem_slitPlane hX |> slitPlane_ne_zero
  set F₁ : ℝ → ℂ := fun y => fresnelAuxF (zf y) *
    Complex.cos ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I)
  set η : ℝ → ℂ := fun y => (1 / 2 - fresnelAuxG (zf y) *
    Complex.sin ((π * y ^ 2 / 2 : ℝ) - (π * X * y : ℝ) * I)) / F₁ y
  set ρ : ℝ → ℂ := fun y =>
    cexp (-((2 * (π * X * y) : ℝ) : ℂ) - ((2 * (π * y ^ 2 / 2) : ℝ) : ℂ) * I)
  set θI : ℝ → ℝ := fun y => arg (fresH X y) - m * arg (zf y)
  set θII : ℝ → ℝ := fun y => (-arg (zf y) + arg (1 + epsF (zf y))) +
    (π * y ^ 2 / 2 + arg (1 + ρ y)) + arg (1 + η y) - m * arg (zf y)
  have hpow : ∀ y, HasPhase ((zf y) ^ m) (m * arg (zf y)) := fun y => (hasPhase_arg _).pow m
  have hpow0 : ∀ y, (zf y) ^ m ≠ 0 := fun y => pow_ne_zero _ (hzf0 y)
  -- region I
  have pI : ∀ y ∈ Icc 0 ys, fresH X y / (zf y) ^ m ≠ 0 ∧
      HasPhase (fresH X y / (zf y) ^ m) (θI y) := by
    intro y hy
    have hre := hS.regionI hy.1 hy.2
    refine ⟨div_ne_zero (fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre) (hpow0 y), ?_⟩
    rw [div_eq_mul_inv]
    exact ((hasPhase_arg _).mul (hpow y).inv).congr (by ring)
  -- region II
  have hII : ∀ y ∈ Icc ys X, fresH X y = F₁ y * (1 + η y) := by
    intro y hy
    have h4 := (hS.regionII hy.1 hy.2).1
    have hF : F₁ y ≠ 0 := fun h => by simp only [F₁] at h; rw [h, norm_zero] at h4; norm_num at h4
    simp only [η, fresH]
    field_simp
    simp only [F₁, zf]
    ring
  have pII : ∀ y ∈ Icc ys X, fresH X y / (zf y) ^ m ≠ 0 ∧
      HasPhase (fresH X y / (zf y) ^ m) (θII y) := by
    intro y hy
    obtain ⟨h4, hη, hρ, hph⟩ := hS.regionII hy.1 hy.2
    have hre := (re_pos_abs_arg_one_add_le hη (by norm_num)).1
    have hF : F₁ y ≠ 0 := fun h => by simp only [F₁] at h; rw [h, norm_zero] at h4; norm_num at h4
    rw [hII y hy]
    refine ⟨div_ne_zero (mul_ne_zero hF fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre)
      (hpow0 y), ?_⟩
    rw [div_eq_mul_inv]
    exact ((hph.mul (hasPhase_arg (1 + η y))).mul (hpow y).inv).congr (by ring)
  -- continuity
  have cI : ContinuousOn θI (Icc 0 ys) := by
    refine ContinuousOn.sub (ContinuousOn.arg_comp (continuous_fresH X).continuousOn fun y hy =>
      mem_slitPlane_of_re_pos (hS.regionI hy.1 hy.2)) (continuousOn_const.mul ?_)
    exact ContinuousOn.arg_comp (by fun_prop) fun y _ => right_mem_slitPlane hX
  have cII : ContinuousOn θII (Icc ys X) := by
    have hyI : ∀ y ∈ Icc ys X, y ∈ Icc 0 X := fun y hy => ⟨hys0.trans hy.1, hy.2⟩
    have c1 : ContinuousOn (fun y => arg (zf y)) (Icc ys X) :=
      ContinuousOn.arg_comp (by fun_prop) fun y _ => right_mem_slitPlane hX
    have c2 : ContinuousOn (fun y => arg (1 + epsF (zf y))) (Icc ys X) :=
      ContinuousOn.arg_comp (by have := continuous_epsF; fun_prop) fun y hy =>
        mem_slitPlane_of_re_pos
          (re_pos_abs_arg_one_add_le (hS.eps_right (hyI y hy)).1 (by norm_num)).1
    have c3 : ContinuousOn (fun y => arg (1 + ρ y)) (Icc ys X) :=
      ContinuousOn.arg_comp (by fun_prop) fun y hy =>
        mem_slitPlane_of_re_pos
          (re_pos_abs_arg_one_add_le (hS.regionII hy.1 hy.2).2.2.1 (by norm_num)).1
    have c4 : ContinuousOn (fun y => arg (1 + η y)) (Icc ys X) := by
      refine ContinuousOn.arg_comp ?_ fun y hy =>
        mem_slitPlane_of_re_pos
          (re_pos_abs_arg_one_add_le (hS.regionII hy.1 hy.2).2.1 (by norm_num)).1
      refine continuousOn_const.add (ContinuousOn.div ?_ ?_ fun y hy => ?_)
      · have := differentiable_fresnelAuxG.continuous; fun_prop
      · have := differentiable_fresnelAuxF.continuous; fun_prop
      · have h4 := (hS.regionII hy.1 hy.2).1
        intro h; simp only [F₁] at h; rw [h, norm_zero] at h4; norm_num at h4
    exact ((((c1.neg.add c2).add ((by fun_prop : ContinuousOn (fun y : ℝ => π * y ^ 2 / 2)
      (Icc ys X)).add c3)).add c4).sub (continuousOn_const.mul c1))
  -- bounds
  have hargs : ∀ y ∈ Icc 0 ys, |arg (zf y)| ≤ π / 128 := by
    intro y hy
    refine (abs_arg_le_of_re_pos (by simpa [zf] using hX)).trans ?_
    have hn : X ≤ ‖zf y‖ := norm_right_ge
    have him : |(zf y).im| = y := by simp [zf, abs_of_nonneg hy.1]
    rw [him]
    have : y / ‖zf y‖ ≤ 1 / 64 := by
      rw [div_le_iff₀ (by linarith)]; linarith [hy.2, hS.ys_div_X]
    calc π / 2 * (y / ‖zf y‖) ≤ π / 2 * (1 / 64) := by gcongr
      _ = π / 128 := by ring
  have hm : θI ys = θII ys := by
    have h1 := (pI ys ⟨hys0, le_rfl⟩).2
    have h2 := (pII ys ⟨le_rfl, hysX.le⟩).2
    refine h1.eq h2 (pI ys ⟨hys0, le_rfl⟩).1 ?_
    obtain ⟨-, hη, hρ, -⟩ := hS.regionII (le_refl ys) hysX.le
    have a1 : |arg (fresH X ys)| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (hS.regionI hys0 le_rfl))
    have a2 : |arg (1 + η ys)| ≤ π / 2 * (1 / 4 / (1 - 1 / 4)) :=
      (re_pos_abs_arg_one_add_le hη (by norm_num)).2
    have a3 : |arg (1 + ρ ys)| ≤ π / 2 * (1 / 16 / (1 - 1 / 16)) :=
      (re_pos_abs_arg_one_add_le hρ (by norm_num)).2
    have a4 : |arg (1 + epsF (zf ys))| ≤ π / 2 * (1 / 16 / (1 - 1 / 16)) :=
      (re_pos_abs_arg_one_add_le (hS.eps_right ⟨hys0, hysX.le⟩).1 (by norm_num)).2
    have a5 := hargs ys ⟨hys0, le_rfl⟩
    have a6 : π * ys ^ 2 / 2 ≤ 1 / 16 := hS.a_small
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hmarg : |(m : ℝ) * arg (zf ys)| ≤ m * (π / 128) := by
      rw [abs_mul, abs_of_nonneg hm0]; exact mul_le_mul_of_nonneg_left a5 hm0
    have key : θI ys - θII ys = arg (fresH X ys) + arg (zf ys) - arg (1 + epsF (zf ys)) -
        π * ys ^ 2 / 2 - arg (1 + ρ ys) - arg (1 + η ys) := by
      simp only [θI, θII]; ring
    rw [key]
    rw [abs_lt] at a1 ⊢
    rw [abs_le] at a2 a3 a4 a5
    have : 0 ≤ π * ys ^ 2 / 2 := by positivity
    norm_num at a2 a3 a4
    have hπ3 := Real.pi_gt_three
    constructor <;> linarith
  set θ : ℝ → ℝ := fun y => if y ≤ ys then θI y else θII y with hθ
  have eI : EqOn θ θI (Icc 0 ys) := fun y hy => by simp [hθ, hy.2]
  have eII : EqOn θ θII (Icc ys X) := fun y hy => by
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp [hθ, hm]
    · simp [hθ, not_le.2 h]
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · rw [(Icc_union_Icc_eq_Icc hys0 hysX.le).symm]
    exact ContinuousOn.union_of_isClosed (cI.congr eI) (cII.congr eII) isClosed_Icc isClosed_Icc
  · intro y hy
    by_cases h : y ≤ ys
    · rw [eI ⟨hy.1, h⟩]; exact pI y ⟨hy.1, h⟩
    · rw [eII ⟨(not_le.1 h).le, hy.2⟩]; exact pII y ⟨(not_le.1 h).le, hy.2⟩
  · rw [eI ⟨le_rfl, hys0⟩]
    simp only [θI, zf, ofReal_zero, zero_mul, add_zero]
    have hfR := (fresnelAuxR_pos hX.le).1
    have e : fresH X 0 = ((1 / 2 + fresnelAuxFR X : ℝ) : ℂ) := by
      simp [fresH, fresnelAuxF_ofReal]
    rw [e, arg_ofReal_of_nonneg (by linarith), arg_ofReal_of_nonneg hX.le]
    simp
  · rw [eII ⟨hysX.le, le_rfl⟩]
    obtain ⟨-, hη, hρ, -⟩ := hS.regionII hysX.le le_rfl
    have a2 : |arg (1 + η X)| ≤ π / 2 * (1 / 4 / (1 - 1 / 4)) :=
      (re_pos_abs_arg_one_add_le hη (by norm_num)).2
    have a3 : |arg (1 + ρ X)| ≤ π / 2 * (1 / 16 / (1 - 1 / 16)) :=
      (re_pos_abs_arg_one_add_le hρ (by norm_num)).2
    have a4 : |arg (1 + epsF (zf X))| ≤ π / 2 * (1 / 16 / (1 - 1 / 16)) :=
      (re_pos_abs_arg_one_add_le (hS.eps_right ⟨hX.le, le_rfl⟩).1 (by norm_num)).2
    have hd : arg (zf X) = π / 4 := arg_diag hX
    simp only [θII]
    rw [hd]
    rw [abs_le] at a2 a3 a4 ⊢
    constructor <;> nlinarith

end FresSide

end Azurite.DLMF
