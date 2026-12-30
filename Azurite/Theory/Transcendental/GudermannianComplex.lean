/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.SchanuelCorollaries
public import Azurite.Theory.Transcendental.InverseHyp

@[expose] public section

/-!
# The complex Gudermannian function and its inverse

`cgd z = 2 arctan (tanh (z/2))` and `cgdInv z = 2 arctanh (tan (z/2))`, with the principal values of the inverse functions.  With
`swapC (x + yi) = y + xi` this is `cgdInv z = swapC (cgd (swapC z))` (`cgdInv_eq_swap`).

* `cgd_eq`: `gd (x + yi) = gdArg x y + gdLog x y i`, and `cgdInv_eq`: `gd⁻¹ (x + yi) = gdLog y x + gdArg y x i`, for the real functions
  `gdArg x y = arg (cos y + i sinh x)` and `gdLog x y = artanh (sin y/cosh x)`.
* `irrational_gdArg`, `irrational_gdLog`: these are irrational for rational `x` and `y`, for `x ≠ 0` and for `y ≠ 0`, by Schanuel's theorem.
* `gdArg_sub`, `gdLog_sub`: the differences to `x` and to `y` as an arctangent and an area tangent, for small numbers.
-/

namespace Azurite

open Complex

/-- `arg (cos y + i sinh x)`. -/
noncomputable def gdArg (x y : ℝ) : ℝ := arg ⟨Real.cos y, Real.sinh x⟩

/-- `artanh (sin y/cosh x)`. -/
noncomputable def gdLog (x y : ℝ) : ℝ := Real.log ((Real.cosh x + Real.sin y) / (Real.cosh x - Real.sin y)) / 2

/-- **The Gudermannian function**, `2 arctan (tanh (z/2))`. -/
noncomputable def cgd (z : ℂ) : ℂ := 2 * arctan (tanh (z / 2))

/-- **The inverse Gudermannian function**, `2 arctanh (tan (z/2))`. -/
noncomputable def cgdInv (z : ℂ) : ℂ := 2 * carctanh (tan (z / 2))

/-! ### The parts -/

/-- Not a zero of `cosh z`. -/
theorem gd_pos {x y : ℝ} (h : x ≠ 0 ∨ Real.cos y ≠ 0) : 0 < Real.cosh x + Real.sin y ∧ 0 < Real.cosh x - Real.sin y := by
  have h1 := Real.sin_sq_add_cos_sq y
  have h2 := Real.one_le_cosh x
  have h3 := Real.neg_one_le_sin y
  have h4 := Real.sin_le_one y
  rcases h with h | h
  · have := (Real.one_lt_cosh (x := x)).mpr h
    constructor <;> linarith
  · have h5 : 0 < Real.cos y ^ 2 := by positivity
    constructor <;> nlinarith

theorem cosh_mk (x y : ℝ) : cosh (⟨x, y⟩ : ℂ) = ⟨Real.cosh x * Real.cos y, Real.sinh x * Real.sin y⟩ := by
  rw [show (⟨x, y⟩ : ℂ) = x + y * I by apply Complex.ext <;> simp, cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext <;> simp only [mul_re, add_re, I_re, I_im, mul_im, add_im, ofReal_re, ofReal_im] <;> ring

theorem sinh_mk (x y : ℝ) : sinh (⟨x, y⟩ : ℂ) = ⟨Real.sinh x * Real.cos y, Real.cosh x * Real.sin y⟩ := by
  rw [show (⟨x, y⟩ : ℂ) = x + y * I by apply Complex.ext <;> simp, sinh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext <;> simp only [mul_re, add_re, I_re, I_im, mul_im, add_im, ofReal_re, ofReal_im] <;> ring

/-- **The parts of `gd (x + yi)`**, for `cos y ≠ 0` or `x ≠ 0`, and if `x + yi` is no odd multiple of `πi`. -/
theorem cgd_eq {x y : ℝ} (h : x ≠ 0 ∨ Real.cos y ≠ 0) (h' : cosh ((⟨x, y⟩ : ℂ) / 2) ≠ 0) : cgd ⟨x, y⟩ = ⟨gdArg x y, gdLog x y⟩ := by
  obtain ⟨p1, p2⟩ := gd_pos h
  set z : ℂ := ⟨x, y⟩ with hz
  have e2 : z = 2 * (z / 2) := by ring
  have hc : cosh z = cosh (z / 2) ^ 2 + sinh (z / 2) ^ 2 := by conv_lhs => rw [e2, cosh_two_mul]
  have hs : sinh z = 2 * sinh (z / 2) * cosh (z / 2) := by conv_lhs => rw [e2, sinh_two_mul]
  have hq := cosh_sq (z / 2)
  have hprod : (cosh (z / 2) + I * sinh (z / 2)) * (cosh (z / 2) - I * sinh (z / 2)) = cosh z := by
    rw [hc]; linear_combination -sinh (z / 2) ^ 2 * I_sq
  -- `cosh z ≠ 0`
  have hcc : cosh z * (starRingEnd ℂ) (cosh z) = (((Real.cosh x + Real.sin y) * (Real.cosh x - Real.sin y) : ℝ) : ℂ) := by
    rw [mul_conj, hz, cosh_mk, normSq_apply]
    congr 1
    have a1 := Real.cosh_sq x
    have a2 := Real.sin_sq_add_cos_sq y
    show Real.cosh x * Real.cos y * (Real.cosh x * Real.cos y) + Real.sinh x * Real.sin y * (Real.sinh x * Real.sin y) = _
    linear_combination Real.cosh x ^ 2 * a2 - Real.sin y ^ 2 * a1
  have hz0 : cosh z ≠ 0 := fun h0 => by
    rw [h0, zero_mul, eq_comm, ofReal_eq_zero] at hcc
    exact (mul_pos p1 p2).ne' hcc
  rw [← hprod] at hz0
  have n1 := left_ne_zero_of_mul hz0
  have n2 := right_ne_zero_of_mul hz0
  rw [hprod] at hz0
  -- the argument of the logarithm
  have hw : (1 + tanh (z / 2) * I) / (1 - tanh (z / 2) * I) = (((Real.cosh x + Real.sin y : ℝ))⁻¹ : ℝ) * (⟨Real.cos y, Real.sinh x⟩ : ℂ) := by
    have a1 : (1 + tanh (z / 2) * I) / (1 - tanh (z / 2) * I) = (1 + I * sinh z) / cosh z := by
      rw [tanh_eq_sinh_div_cosh, show 1 + sinh (z / 2) / cosh (z / 2) * I = (cosh (z / 2) + I * sinh (z / 2)) / cosh (z / 2) by field_simp,
        show 1 - sinh (z / 2) / cosh (z / 2) * I = (cosh (z / 2) - I * sinh (z / 2)) / cosh (z / 2) by field_simp,
        div_div_div_cancel_right₀ h', div_eq_div_iff n2 hz0, ← hprod, hs]
      linear_combination (cosh (z / 2) - I * sinh (z / 2)) * (sinh (z / 2) ^ 2 * I_sq + hq)
    have a2 : (⟨Real.cos y, Real.sinh x⟩ : ℂ) * cosh z = (1 + I * sinh z) * ((Real.cosh x + Real.sin y : ℝ) : ℂ) := by
      have b1 := Real.cosh_sq x
      have b2 := Real.sin_sq_add_cos_sq y
      rw [hz, cosh_mk, sinh_mk]
      apply Complex.ext
      · simp only [mul_re, add_re, one_re, I_re, I_im, mul_im, add_im, one_im, ofReal_re, ofReal_im]
        linear_combination Real.sin y * b1 + Real.cosh x * b2
      · simp only [mul_re, add_re, one_re, I_re, I_im, mul_im, add_im, one_im, ofReal_re, ofReal_im]
        ring
    rw [a1, ofReal_inv, div_eq_iff hz0, mul_assoc, a2]
    have : ((Real.cosh x + Real.sin y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr p1.ne'
    field_simp
  have hn : ‖(⟨Real.cos y, Real.sinh x⟩ : ℂ)‖ ^ 2 = (Real.cosh x + Real.sin y) * (Real.cosh x - Real.sin y) := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    have a1 := Real.cosh_sq x
    have a2 := Real.sin_sq_add_cos_sq y
    show Real.cos y * Real.cos y + Real.sinh x * Real.sinh x = _
    linear_combination a2 - a1
  have hn0 : 0 < ‖(⟨Real.cos y, Real.sinh x⟩ : ℂ)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at hn
    linarith [mul_pos p1 p2]
  have hl : log ((((Real.cosh x + Real.sin y : ℝ))⁻¹ : ℝ) * (⟨Real.cos y, Real.sinh x⟩ : ℂ)) = ⟨-gdLog x y, gdArg x y⟩ := by
    rw [log_ofReal_mul (inv_pos.mpr p1) (norm_pos_iff.mp hn0)]
    apply Complex.ext
    · rw [add_re, ofReal_re, log_re]
      unfold gdLog
      have := congrArg Real.log hn
      rw [Real.log_pow, Real.log_mul p1.ne' p2.ne'] at this
      push_cast at this
      rw [Real.log_inv, Real.log_div p1.ne' p2.ne']
      linarith
    · rw [add_im, ofReal_im, log_im, zero_add]; rfl
  unfold cgd arctan
  rw [hw, hl, show ∀ v : ℂ, 2 * (-I / 2 * v) = -I * v from fun v => by ring]
  apply Complex.ext <;> simp only [mul_re, neg_re, I_re, I_im, mul_im, neg_im] <;> ring

theorem cgdInv_eq_swap (z : ℂ) : cgdInv z = swapC (cgd (swapC z)) := by
  have h1 : ∀ w : ℂ, swapC (tan w) = tanh (swapC w) := fun w => by
    rw [swapC_eq, swapC_eq, mul_comm Complex.I ((starRingEnd ℂ) w), tanh_mul_I, tan_conj, mul_comm]
  have h2 : ∀ w : ℂ, swapC (2 * w) = 2 * swapC w := fun w => by
    rw [swapC_eq, swapC_eq, map_mul, map_ofNat]; ring
  have h3 : swapC (z / 2) = swapC z / 2 := by rw [swapC_eq, swapC_eq, map_div₀, map_ofNat]; ring
  unfold cgdInv cgd carctanh
  rw [h1, h3, h2]

/-- **The parts of `gd⁻¹ (x + yi)`.** -/
theorem cgdInv_eq {x y : ℝ} (h : y ≠ 0 ∨ Real.cos x ≠ 0) (h' : cosh ((⟨y, x⟩ : ℂ) / 2) ≠ 0) : cgdInv ⟨x, y⟩ = ⟨gdLog y x, gdArg y x⟩ := by
  rw [cgdInv_eq_swap, show swapC (⟨x, y⟩ : ℂ) = ⟨y, x⟩ from rfl, cgd_eq h h']
  rfl

theorem gdArg_neg {x : ℝ} (hx : x ≠ 0) (y : ℝ) : gdArg (-x) y = -gdArg x y := by
  have e : (⟨Real.cos y, Real.sinh (-x)⟩ : ℂ) = (starRingEnd ℂ) ⟨Real.cos y, Real.sinh x⟩ := by
    rw [Real.sinh_neg]; rfl
  unfold gdArg
  rw [e, arg_conj, ite_eq_right]
  intro h
  exact hx (Real.sinh_eq_zero.mp (arg_eq_pi_iff.mp h).2)

theorem gdArg_neg_right (x y : ℝ) : gdArg x (-y) = gdArg x y := by unfold gdArg; rw [Real.cos_neg]

theorem gdLog_neg_left (x y : ℝ) : gdLog (-x) y = gdLog x y := by unfold gdLog; rw [Real.cosh_neg]

theorem gdLog_neg (x y : ℝ) : gdLog x (-y) = -gdLog x y := by
  unfold gdLog
  rw [Real.sin_neg, sub_neg_eq_add, ← sub_eq_add_neg, show (Real.cosh x - Real.sin y) / (Real.cosh x + Real.sin y)
    = ((Real.cosh x + Real.sin y) / (Real.cosh x - Real.sin y))⁻¹ from (inv_div _ _).symm, Real.log_inv, neg_div]

theorem gdArg_zero (y : ℝ) : gdArg 0 y = if Real.cos y < 0 then Real.pi else 0 := by
  have e : (⟨Real.cos y, Real.sinh 0⟩ : ℂ) = ((Real.cos y : ℝ) : ℂ) := by rw [Real.sinh_zero]; rfl
  unfold gdArg
  rw [e]
  split_ifs with h0
  · exact arg_ofReal_of_neg h0
  · exact arg_ofReal_of_nonneg (not_lt.mp h0)

theorem gdLog_zero (x : ℝ) : gdLog x 0 = 0 := by
  unfold gdLog
  rw [Real.sin_zero, add_zero, sub_zero, div_self (Real.cosh_pos x).ne', Real.log_one, zero_div]

/-- For `cos y > 0`. -/
theorem gdArg_of_cos_pos {y : ℝ} (h : 0 < Real.cos y) (x : ℝ) : gdArg x y = Real.arctan (Real.sinh x / Real.cos y) := by
  unfold gdArg
  have hz : (⟨Real.cos y, Real.sinh x⟩ : ℂ) ≠ 0 := fun h0 => h.ne' (congrArg re h0)
  have h1 : |arg ⟨Real.cos y, Real.sinh x⟩| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  rw [← Real.arctan_tan h2 h3, tan_arg]

/-- For `cos y < 0` and `x > 0`. -/
theorem gdArg_of_cos_neg {x y : ℝ} (hx : 0 < x) (h : Real.cos y < 0) :
    gdArg x y = Real.pi - Real.arctan (Real.sinh x / -Real.cos y) := by
  have hs := Real.sinh_pos_iff.mpr hx
  have e := gdArg_of_cos_pos (y := Real.pi - y) (by rw [Real.cos_pi_sub]; linarith) (-x)
  rw [gdArg_neg hx.ne', Real.cos_pi_sub, Real.sinh_neg, neg_div, Real.arctan_neg, neg_inj] at e
  rw [← e]
  unfold gdArg
  rw [Real.cos_pi_sub]
  have e1 : (⟨Real.cos y, Real.sinh x⟩ : ℂ) = -(starRingEnd ℂ) ⟨-Real.cos y, Real.sinh x⟩ := by
    apply Complex.ext <;> simp
  rw [e1, arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hs), arg_conj, ite_eq_right]
  · ring
  · intro h0
    exact hs.ne' (arg_eq_pi_iff.mp h0).2

/-- `π/2` up to `1/sinh x`. -/
theorem abs_gdArg_sub_le {x : ℝ} (hx : 0 < x) (y : ℝ) : |gdArg x y - Real.pi / 2| ≤ 1 / Real.sinh x := by
  have hs := Real.sinh_pos_iff.mpr hx
  have hz : (⟨Real.cos y, Real.sinh x⟩ : ℂ) ≠ 0 := fun h0 => hs.ne' (congrArg im h0)
  have key : ∀ {c : ℝ}, 0 < c → c ≤ 1 → |Real.arctan (Real.sinh x / c) - Real.pi / 2| ≤ 1 / Real.sinh x := fun {c} h0 h1 => by
    have e : Real.arctan (Real.sinh x / c) = Real.pi / 2 - Real.arctan (c / Real.sinh x) := by
      rw [← Real.arctan_inv_of_pos (div_pos h0 hs), inv_div]
    have h2 := Real.arctan_nonneg.mpr (div_pos h0 hs).le
    have h3 := Real.arctan_le_self (div_pos h0 hs).le
    have h4 : c / Real.sinh x ≤ 1 / Real.sinh x := div_le_div_of_nonneg_right h1 hs.le
    rw [e, abs_le]
    constructor <;> linarith
  rcases lt_trichotomy (Real.cos y) 0 with h | h | h
  · rw [gdArg_of_cos_neg hx h, show Real.pi - Real.arctan (Real.sinh x / -Real.cos y) - Real.pi / 2
      = -(Real.arctan (Real.sinh x / -Real.cos y) - Real.pi / 2) by ring, abs_neg]
    exact key (by linarith) (by linarith [Real.neg_one_le_cos y])
  · unfold gdArg
    have e : (⟨0, Real.sinh x⟩ : ℂ) = ((Real.sinh x : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp only [mul_re, I_re, I_im, mul_im, ofReal_re, ofReal_im] <;> ring
    rw [h, e, arg_ofReal_mul hs _, arg_I, sub_self, abs_zero]
    positivity
  · rw [gdArg_of_cos_pos h]; exact key h (Real.cos_le_one y)

/-! ### Small numbers -/

/-- `gdArg x y − x` for `0 < x < π/2` and `cos y > 0`. -/
theorem gdArg_sub {x y : ℝ} (hx : 0 < x) (hx1 : x < Real.pi / 2) (hy : 0 < Real.cos y) :
    gdArg x y - x = Real.arctan ((Real.sinh x * Real.cos x - Real.sin x * Real.cos y)
      / (Real.cos x * Real.cos y + Real.sinh x * Real.sin x)) := by
  have hs := Real.sinh_pos_iff.mpr hx
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  rw [gdArg_of_cos_pos hy]
  set θ := Real.arctan (Real.sinh x / Real.cos y) with hθ
  have t1 : 0 < θ := Real.arctan_pos.mpr (div_pos hs hy)
  have t2 := Real.arctan_lt_pi_div_two (Real.sinh x / Real.cos y)
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, t2⟩
  have ht : Real.sin θ * Real.cos y = Real.sinh x * Real.cos θ := by
    have := Real.tan_arctan (Real.sinh x / Real.cos y)
    rw [← hθ, Real.tan_eq_sin_div_cos, div_eq_div_iff hcθ.ne' hy.ne'] at this
    exact this
  rw [← Real.arctan_tan (x := θ - x) (by linarith) (by linarith), Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub]
  congr 1
  have hd : 0 < Real.cos x * Real.cos y + Real.sinh x * Real.sin x := by positivity
  have hd' : 0 < Real.cos θ * Real.cos x + Real.sin θ * Real.sin x := by
    have : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t1 (by linarith)
    positivity
  rw [div_eq_div_iff hd'.ne' hd.ne']
  linear_combination (Real.cos x ^ 2 + Real.sin x ^ 2) * ht

/-- `gdLog x y − y` as `artanh v`. -/
theorem gdLog_sub {x y : ℝ} (h : x ≠ 0 ∨ Real.cos y ≠ 0) (hd : 0 < Real.cosh x * Real.cosh y - Real.sin y * Real.sinh y) :
    let v := (Real.sin y * Real.cosh y - Real.sinh y * Real.cosh x) / (Real.cosh x * Real.cosh y - Real.sin y * Real.sinh y)
    |v| < 1 ∧ gdLog x y - y = Real.log ((1 + v) / (1 - v)) / 2 := by
  obtain ⟨p1, p2⟩ := gd_pos h
  dsimp only
  set D := Real.cosh x * Real.cosh y - Real.sin y * Real.sinh y with hD
  set N := Real.sin y * Real.cosh y - Real.sinh y * Real.cosh x with hN
  have e1 : D + N = (Real.cosh x + Real.sin y) * Real.exp (-y) := by rw [← Real.cosh_sub_sinh]; ring
  have e2 : D - N = (Real.cosh x - Real.sin y) * Real.exp y := by rw [← Real.cosh_add_sinh]; ring
  have q1 : 0 < D + N := by rw [e1]; exact mul_pos p1 (Real.exp_pos _)
  have q2 : 0 < D - N := by rw [e2]; exact mul_pos p2 (Real.exp_pos _)
  refine ⟨by rw [abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]; constructor <;> linarith, ?_⟩
  rw [show (1 + N / D) / (1 - N / D) = (D + N) / (D - N) by
    rw [show 1 + N / D = (D + N) / D by field_simp, show 1 - N / D = (D - N) / D by field_simp, div_div_div_cancel_right₀ hd.ne'],
    e1, e2, Real.log_div (by positivity) (by positivity), Real.log_mul p1.ne' (Real.exp_pos _).ne', Real.log_mul p2.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  unfold gdLog
  rw [Real.log_div p1.ne' p2.ne']
  ring

theorem gdLog_eq {x y : ℝ} : gdLog x y = Real.log ((1 + Real.sin y / Real.cosh x) / (1 - Real.sin y / Real.cosh x)) / 2 := by
  have hc := Real.cosh_pos x
  unfold gdLog
  rw [show 1 + Real.sin y / Real.cosh x = (Real.cosh x + Real.sin y) / Real.cosh x by field_simp,
    show 1 - Real.sin y / Real.cosh x = (Real.cosh x - Real.sin y) / Real.cosh x by field_simp, div_div_div_cancel_right₀ hc.ne']

/-! ### Irrationality -/

theorem cos_ratCast_ne_zero (q : ℚ) : Real.cos q ≠ 0 := fun h => by
  by_cases hq : q = 0
  · rw [hq, Rat.cast_zero, Real.cos_zero] at h; exact one_ne_zero h
  · exact hq (eq_zero_of_isAlgebraic_sin (Or.inr (by rw [h]; exact isAlgebraic_zero)))

theorem sin_ratCast_ne_zero {q : ℚ} (hq : q ≠ 0) : Real.sin q ≠ 0 := fun h =>
  hq (eq_zero_of_isAlgebraic_sin (Or.inl (by rw [h]; exact isAlgebraic_zero)))

/-- `e^x` is algebraic over any field over which `sinh x` is. -/
theorem AlgOver.exp_of_sinh {T : Set ℂ} {x : ℂ} (h : AlgOver T (Complex.sinh x)) : AlgOver T (Complex.exp x) := by
  have h1 : AlgOver T (Complex.exp (x * Complex.I * Complex.I)) := AlgOver.exp_mul_I true (by
    simp only [↓reduceIte]
    rw [Complex.sin_mul_I]; exact h.mul .I)
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.exp_neg] at h1
  simpa using h1.inv

/-- `sinh x` and `cosh x` are algebraic over any field over which `e^x` is. -/
theorem AlgOver.hyp {T : Set ℂ} {x : ℂ} (h : AlgOver T (Complex.exp x)) : AlgOver T (Complex.sinh x) ∧ AlgOver T (Complex.cosh x) := by
  have hi : AlgOver T (Complex.exp (-x)) := by rw [Complex.exp_neg]; exact h.inv
  constructor
  · rw [Complex.sinh]
    simpa [div_eq_mul_inv, sub_eq_add_neg] using (h.add hi.neg).mul (AlgOver.rat (T := T) (1 / 2))
  · rw [Complex.cosh]
    simpa [div_eq_mul_inv] using (h.add hi).mul (AlgOver.rat (T := T) (1 / 2))

/-- **`gdArg x y` is irrational** for rational `x ≠ 0` and `y`. -/
theorem irrational_gdArg {x : ℚ} (hx : x ≠ 0) (y : ℚ) : Irrational (gdArg x y) := by
  rintro ⟨a, ha⟩
  have hxr : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hsx : Real.sinh x ≠ 0 := fun h => hxr (Real.sinh_eq_zero.mp h)
  set z : ℂ := ⟨Real.cos y, Real.sinh x⟩ with hz
  have hz0 : z ≠ 0 := fun h => hsx (congrArg im h)
  have hn := norm_pos_iff.mpr hz0
  have e : Real.sinh x * Real.cos a = Real.cos y * Real.sin a := by
    have h1 : Real.sin a = Real.sinh x / ‖z‖ := by rw [ha]; exact sin_arg z
    have h2 : Real.cos a = Real.cos y / ‖z‖ := by rw [ha]; exact cos_arg hz0
    rw [h1, h2]; ring
  have hca := cos_ratCast_ne_zero a
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, Real.sin_zero, Real.cos_zero, mul_one, mul_zero] at e
    exact hsx e
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  set T : Set ℂ := {Complex.exp (((a : ℝ) : ℂ) * I)} with hT
  have hE : AlgOver T (Complex.exp (((a : ℝ) : ℂ) * I)) := .of_mem rfl
  have hY : AlgOver T (Complex.exp (((y : ℝ) : ℂ) * I)) := by
    have h1 := hE.exp_rat_mul (y / a)
    have e1 : ((y / a : ℚ) : ℂ) * (((a : ℝ) : ℂ) * I) = ((y : ℝ) : ℂ) * I := by
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
      push_cast; field_simp
    rwa [e1] at h1
  have hs : AlgOver T (Complex.sinh ((x : ℝ) : ℂ)) := by
    have e1 : Complex.sinh ((x : ℝ) : ℂ) = Complex.cos ((y : ℝ) : ℂ) * Complex.sin ((a : ℝ) : ℂ) * (Complex.cos ((a : ℝ) : ℂ))⁻¹ := by
      have : Complex.cos ((a : ℝ) : ℂ) ≠ 0 := by rw [← ofReal_cos]; exact_mod_cast hca
      rw [eq_mul_inv_iff_mul_eq₀ this, ← ofReal_sinh, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_mul, ← ofReal_mul, e]
    rw [e1]
    have c1 := AlgOver.trig false hY
    have c2 := AlgOver.trig true hE
    have c3 := AlgOver.trig false hE
    simp only [Bool.false_eq_true, ↓reduceIte] at c1 c2 c3
    exact (c1.mul c2).mul c3.inv
  have h := le_card_of_schanuel (linearIndependent_real_I hxr har) T
    (fun i => by
      fin_cases i
      · simpa using AlgOver.rat (T := T) x
      · simpa using (AlgOver.rat (T := T) a).mul .I)
    (fun i => by
      fin_cases i
      · exact hs.exp_of_sinh
      · exact hE)
  rw [hT, Cardinal.mk_singleton] at h
  norm_num at h

/-- **`gdLog x y` is irrational** for rational `x` and `y ≠ 0`. -/
theorem irrational_gdLog (x : ℚ) {y : ℚ} (hy : y ≠ 0) : Irrational (gdLog x y) := by
  rintro ⟨b, hb⟩
  have hyr : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hsy := sin_ratCast_ne_zero hy
  obtain ⟨p1, p2⟩ := gd_pos (x := x) (y := y) (Or.inr (cos_ratCast_ne_zero y))
  have e : Real.sin y * Real.cosh b = Real.cosh x * Real.sinh b := by
    have h1 : Real.exp (2 * b) * (Real.cosh x - Real.sin y) = Real.cosh x + Real.sin y := by
      rw [hb]
      unfold gdLog
      rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (div_pos p1 p2), div_mul_cancel₀ _ p2.ne']
    have h2 : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.cosh_eq (b : ℝ), Real.sinh_eq (b : ℝ)]
    rw [h2] at h1
    have h4 := (Real.exp_pos (b : ℝ)).ne'
    refine mul_left_cancel₀ h4 ?_
    linear_combination (Real.sin y / 2 + Real.cosh x / 2) * h3 - h1 / 2
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, Real.sinh_zero, Real.cosh_zero, mul_one, mul_zero] at e
    exact hsy e
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  set T : Set ℂ := {Complex.exp ((b : ℝ) : ℂ)} with hT
  have hE : AlgOver T (Complex.exp ((b : ℝ) : ℂ)) := .of_mem rfl
  have hX : AlgOver T (Complex.exp ((x : ℝ) : ℂ)) := by
    have h1 := hE.exp_rat_mul (x / b)
    have e1 : ((x / b : ℚ) : ℂ) * ((b : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by
      have : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
      push_cast; field_simp
    rwa [e1] at h1
  have hs : AlgOver T (Complex.sin ((y : ℝ) : ℂ)) := by
    have e1 : Complex.sin ((y : ℝ) : ℂ) = Complex.cosh ((x : ℝ) : ℂ) * Complex.sinh ((b : ℝ) : ℂ) * (Complex.cosh ((b : ℝ) : ℂ))⁻¹ := by
      have : Complex.cosh ((b : ℝ) : ℂ) ≠ 0 := by rw [← ofReal_cosh]; exact_mod_cast (Real.cosh_pos _).ne'
      rw [eq_mul_inv_iff_mul_eq₀ this, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul, e]
    rw [e1]
    exact (hX.hyp.2.mul hE.hyp.1).mul hE.hyp.2.inv
  have h := le_card_of_schanuel (linearIndependent_real_I hbr hyr) T
    (fun i => by
      fin_cases i
      · simpa using AlgOver.rat (T := T) b
      · simpa using (AlgOver.rat (T := T) y).mul .I)
    (fun i => by
      fin_cases i
      · exact hE
      · exact AlgOver.exp_mul_I true (by simpa using hs))
  rw [hT, Cardinal.mk_singleton] at h
  norm_num at h

/-- `x + yi` is no zero of `cosh (z/2)` for rational `x` and `y`. -/
theorem cosh_half_ne_zero (x y : ℚ) : cosh ((⟨x, y⟩ : ℂ) / 2) ≠ 0 := by
  have e : (⟨x, y⟩ : ℂ) / 2 = ⟨((x / 2 : ℚ) : ℝ), ((y / 2 : ℚ) : ℝ)⟩ := by
    rw [show (⟨x, y⟩ : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) * ⟨x, y⟩ by push_cast; ring]
    apply Complex.ext
    · rw [re_ofReal_mul]; push_cast; ring
    · rw [im_ofReal_mul]; push_cast; ring
  rw [e, cosh_mk]
  intro h
  exact mul_ne_zero (Real.cosh_pos _).ne' (cos_ratCast_ne_zero _) (congrArg re h)

end Azurite
