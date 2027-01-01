/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.Exp
public import Azurite.Theory.Transcendental.LindemannWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

/-!
# The parts of `arcsin z`, `arccos z` and `arctan z`

For `z = x + yi` let `h = x² + y² − 1` and `D = √(h² + 4y²)`, and

  `δ = √((D + h)/2)`,  `γ = √((D − h)/2)`,  `α = √(1 + δ²)`,  `β = x/α`.

Then `α` and `β` are the numbers of DLMF 4.23.37 and 4.23.38, `δ² = α² − 1` and `γ² = 1 − β²`, without
cancellation, and (4.23.34–4.23.35)

  `arcsin z = arcsin β ± i arsinh δ`,  `arccos z = arccos β ∓ i arsinh δ`

with the upper signs for `y ≥ 0`.  The parts of `arctan z` are `arg (1 − x² − y² + 2xi)/2` for `x ≥ 0` and
`ln ((x² + (1 + y)²)/(x² + (1 − y)²))/4`.

* `quartic_beta`, `quartic_gamma`, `quartic_delta`: the polynomials that `β²`, `γ²` and `δ²` satisfy, factored.
* `irrational_…`: at rational `x` and `y` the parts are irrational, except where they are `0`.  A sine, cosine, … of a part is
  algebraic, and that of a nonzero rational number is not, by the Lindemann–Weierstrass theorem.
-/

namespace Azurite

/-! ### The auxiliary numbers -/

/-- `√((x² + y² − 1)² + 4y²)`. -/
noncomputable def invD (x y : ℝ) : ℝ := √((x ^ 2 + y ^ 2 - 1) ^ 2 + 4 * y ^ 2)

/-- `δ = √(α² − 1)`. -/
noncomputable def invDelta (x y : ℝ) : ℝ := √((invD x y + (x ^ 2 + y ^ 2 - 1)) / 2)

/-- `γ = √(1 − β²)`. -/
noncomputable def invGamma (x y : ℝ) : ℝ := √((invD x y - (x ^ 2 + y ^ 2 - 1)) / 2)

/-- `α` of DLMF 4.23.37. -/
noncomputable def invAlpha (x y : ℝ) : ℝ := √(1 + invDelta x y ^ 2)

/-- `β` of DLMF 4.23.38. -/
noncomputable def invBeta (x y : ℝ) : ℝ := x / invAlpha x y

variable (x y : ℝ)

theorem invD_sq : invD x y ^ 2 = (x ^ 2 + y ^ 2 - 1) ^ 2 + 4 * y ^ 2 := Real.sq_sqrt (by positivity)

theorem abs_le_invD : |x ^ 2 + y ^ 2 - 1| ≤ invD x y := by
  unfold invD
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])

theorem invDelta_nonneg : 0 ≤ invDelta x y := Real.sqrt_nonneg _

theorem invGamma_nonneg : 0 ≤ invGamma x y := Real.sqrt_nonneg _

theorem invDelta_sq : invDelta x y ^ 2 = (invD x y + (x ^ 2 + y ^ 2 - 1)) / 2 :=
  Real.sq_sqrt (by linarith [neg_abs_le (x ^ 2 + y ^ 2 - 1), abs_le_invD x y])

theorem invGamma_sq : invGamma x y ^ 2 = (invD x y - (x ^ 2 + y ^ 2 - 1)) / 2 :=
  Real.sq_sqrt (by linarith [le_abs_self (x ^ 2 + y ^ 2 - 1), abs_le_invD x y])

theorem invDelta_mul_invGamma : invDelta x y * invGamma x y = |y| := by
  refine (pow_left_inj₀ (mul_nonneg (invDelta_nonneg x y) (invGamma_nonneg x y)) (abs_nonneg y) two_ne_zero).mp ?_
  rw [mul_pow, invDelta_sq, invGamma_sq, sq_abs]
  linear_combination invD_sq x y / 4

theorem invAlpha_sq : invAlpha x y ^ 2 = 1 + invDelta x y ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_invAlpha : 1 ≤ invAlpha x y := by
  unfold invAlpha
  rw [Real.one_le_sqrt]
  linarith [sq_nonneg (invDelta x y)]

theorem invAlpha_mul_invBeta : invAlpha x y * invBeta x y = x := by
  have := one_le_invAlpha x y
  unfold invBeta
  field_simp

/-- `β² = 1 − γ²`. -/
theorem invBeta_sq : invBeta x y ^ 2 = 1 - invGamma x y ^ 2 := by
  have h1 := one_le_invAlpha x y
  have h2 := invAlpha_mul_invBeta x y
  have h3 := invDelta_mul_invGamma x y
  have h4 := sq_abs y
  have h5 := invAlpha_sq x y
  have h6 : invDelta x y ^ 2 - invGamma x y ^ 2 = x ^ 2 + y ^ 2 - 1 := by rw [invDelta_sq, invGamma_sq]; ring
  refine mul_left_cancel₀ (show invAlpha x y ^ 2 ≠ 0 by positivity) ?_
  rw [← mul_pow, h2, h5]
  rw [← h3] at h4
  linear_combination h4 - h6

theorem abs_invBeta_le_one : |invBeta x y| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, invBeta_sq]
  linarith [sq_nonneg (invGamma x y)]

/-- **The quartic of `β`.** -/
theorem quartic_beta (t : ℝ) :
    x ^ 2 + t ^ 4 - (1 + x ^ 2 + y ^ 2) * t ^ 2 = (invBeta x y ^ 2 - t ^ 2) * (invDelta x y ^ 2 + (1 - t ^ 2)) := by
  have h2 : invBeta x y ^ 2 * (1 + invDelta x y ^ 2) = x ^ 2 := by
    rw [← invAlpha_sq, ← mul_pow, mul_comm, invAlpha_mul_invBeta]
  have h3 := invBeta_sq x y
  have h6 : invDelta x y ^ 2 - invGamma x y ^ 2 = x ^ 2 + y ^ 2 - 1 := by rw [invDelta_sq, invGamma_sq]; ring
  linear_combination -h2 + t ^ 2 * h3 + t ^ 2 * h6

/-- **The quartic of `γ`.** -/
theorem quartic_gamma (t : ℝ) :
    y ^ 2 - t ^ 4 - (x ^ 2 + y ^ 2 - 1) * t ^ 2 = (invGamma x y ^ 2 - t ^ 2) * (invDelta x y ^ 2 + t ^ 2) := by
  have h3 : invDelta x y ^ 2 * invGamma x y ^ 2 = y ^ 2 := by rw [← mul_pow, invDelta_mul_invGamma, sq_abs]
  have h6 : invDelta x y ^ 2 - invGamma x y ^ 2 = x ^ 2 + y ^ 2 - 1 := by rw [invDelta_sq, invGamma_sq]; ring
  linear_combination -h3 + t ^ 2 * h6

/-- **The quartic of `δ`.** -/
theorem quartic_delta (t : ℝ) :
    y ^ 2 - t ^ 4 + (x ^ 2 + y ^ 2 - 1) * t ^ 2 = (invDelta x y ^ 2 - t ^ 2) * (invGamma x y ^ 2 + t ^ 2) := by
  have h3 : invDelta x y ^ 2 * invGamma x y ^ 2 = y ^ 2 := by rw [← mul_pow, invDelta_mul_invGamma, sq_abs]
  have h6 : invDelta x y ^ 2 - invGamma x y ^ 2 = x ^ 2 + y ^ 2 - 1 := by rw [invDelta_sq, invGamma_sq]; ring
  linear_combination -h3 - t ^ 2 * h6

/-! ### Algebraic values -/

theorem isAlgebraic_ratCast (q : ℚ) : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q

theorem isAlgebraic_sqrt {r : ℝ} (h : IsAlgebraic ℚ r) (h0 : 0 ≤ r) : IsAlgebraic ℚ (√r) :=
  IsAlgebraic.of_pow two_pos (by rwa [Real.sq_sqrt h0])

theorem isAlgebraic_inv_parts (a b : ℚ) : IsAlgebraic ℚ (invDelta a b) ∧ IsAlgebraic ℚ (invAlpha a b) ∧ IsAlgebraic ℚ (invBeta a b) := by
  have hD : IsAlgebraic ℚ (invD a b) := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [invD_sq]
    have h := isAlgebraic_ratCast (((a ^ 2 + b ^ 2 - 1) ^ 2 + 4 * b ^ 2 : ℚ))
    push_cast at h
    exact h
  have hd : IsAlgebraic ℚ (invDelta a b) := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [invDelta_sq, div_eq_mul_inv]
    refine (hD.add ?_).mul ?_
    · have h := isAlgebraic_ratCast ((a ^ 2 + b ^ 2 - 1 : ℚ))
      push_cast at h
      exact h
    · have h := isAlgebraic_ratCast ((2⁻¹ : ℚ))
      push_cast at h
      exact h
  have ha : IsAlgebraic ℚ (invAlpha a b) := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [invAlpha_sq]
    exact isAlgebraic_one.add (hd.pow 2)
  exact ⟨hd, ha, (isAlgebraic_ratCast a).mul ha.inv⟩

/-- `e^(iq)` is transcendental for a rational `q ≠ 0`. -/
theorem not_isAlgebraic_exp_mul_I {q : ℚ} (hq : q ≠ 0) : ¬ IsAlgebraic ℚ (Complex.exp (q * Complex.I)) := fun h => by
  have hI : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
  have h1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have hqI : (q : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hq) Complex.I_ne_zero
  refine lindemannWeierstrass ![(q : ℂ) * Complex.I, 0] ![-1, Complex.exp (q * Complex.I)] (fun i => ?_) (fun i j hij => ?_)
    (fun i => ?_) ⟨0, by simp⟩ (by simp)
  · fin_cases i
    · exact (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q).mul hI
    · exact isAlgebraic_zero
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · exact h1.neg
    · exact h

theorem isAlgebraic_ofReal {r : ℝ} (h : IsAlgebraic ℚ r) : IsAlgebraic ℚ (r : ℂ) :=
  h.algebraMap (A := ℂ)

/-- A rational number whose sine or cosine is algebraic is `0`. -/
theorem eq_zero_of_isAlgebraic_sin {q : ℚ} (h : IsAlgebraic ℚ (Real.sin q) ∨ IsAlgebraic ℚ (Real.cos q)) : q = 0 := by
  by_contra hq
  have hI : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
  have h1 : IsAlgebraic ℚ (1 : ℝ) := isAlgebraic_one
  have hsc := Real.sin_sq_add_cos_sq (q : ℝ)
  have both : IsAlgebraic ℚ (Real.sin q) ∧ IsAlgebraic ℚ (Real.cos q) := by
    rcases h with h | h
    · refine ⟨h, IsAlgebraic.of_pow two_pos ?_⟩
      rw [show Real.cos (q : ℝ) ^ 2 = 1 - Real.sin q ^ 2 by linarith]
      exact h1.sub (h.pow 2)
    · refine ⟨IsAlgebraic.of_pow two_pos ?_, h⟩
      rw [show Real.sin (q : ℝ) ^ 2 = 1 - Real.cos q ^ 2 by linarith]
      exact h1.sub (h.pow 2)
  refine not_isAlgebraic_exp_mul_I hq ?_
  rw [Complex.exp_mul_I]
  have e1 : Complex.cos (q : ℂ) = ((Real.cos q : ℝ) : ℂ) := by push_cast; rfl
  have e2 : Complex.sin (q : ℂ) = ((Real.sin q : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2]
  exact (isAlgebraic_ofReal both.2).add ((isAlgebraic_ofReal both.1).mul hI)

/-- A rational number whose exponential is algebraic is `0`. -/
theorem eq_zero_of_isAlgebraic_exp {q : ℚ} (h : IsAlgebraic ℚ (Real.exp q)) : q = 0 := by
  by_contra hq
  exact transcendental_exp_rat hq h

/-! ### Irrationality -/

theorem irrational_arcsin_invBeta {a : ℚ} (ha : a ≠ 0) (b : ℚ) : Irrational (Real.arcsin (invBeta a b)) := by
  rintro ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_invBeta_le_one a b)
  have hs : Real.sin (q : ℝ) = invBeta a b := by rw [hq, Real.sin_arcsin h1 h2]
  have h0 := eq_zero_of_isAlgebraic_sin (Or.inl (hs ▸ (isAlgebraic_inv_parts a b).2.2))
  rw [h0, Rat.cast_zero, Real.sin_zero] at hs
  have := invAlpha_mul_invBeta a b
  rw [← hs, mul_zero] at this
  exact ha (by exact_mod_cast this.symm)

theorem invGamma_ne_zero {y : ℝ} (hy : y ≠ 0) (x : ℝ) : invGamma x y ≠ 0 ∧ invDelta x y ≠ 0 := by
  have h := invDelta_mul_invGamma x y
  have := abs_pos.mpr hy
  constructor <;> intro h0 <;> rw [h0] at h <;> simp only [mul_zero, zero_mul] at h <;> linarith

theorem irrational_arccos_invBeta (a : ℚ) {b : ℚ} (hb : b ≠ 0) : Irrational (Real.arccos (invBeta a b)) := by
  rintro ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_invBeta_le_one a b)
  have hs : Real.cos (q : ℝ) = invBeta a b := by rw [hq, Real.cos_arccos h1 h2]
  have h0 := eq_zero_of_isAlgebraic_sin (Or.inr (hs ▸ (isAlgebraic_inv_parts a b).2.2))
  rw [h0, Rat.cast_zero, Real.cos_zero] at hs
  have := invBeta_sq a b
  rw [← hs] at this
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  exact (invGamma_ne_zero hb' a).1 (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))

theorem irrational_arsinh_invDelta (a : ℚ) {b : ℚ} (hb : b ≠ 0) : Irrational (Real.arsinh (invDelta a b)) := by
  rintro ⟨q, hq⟩
  obtain ⟨hd, ha, -⟩ := isAlgebraic_inv_parts a b
  have hs : Real.exp (q : ℝ) = invDelta a b + invAlpha a b := by rw [hq, Real.exp_arsinh]; rfl
  have h0 := eq_zero_of_isAlgebraic_exp (hs ▸ hd.add ha)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [h0, Rat.cast_zero, eq_comm, Real.arsinh_eq_zero_iff] at hq
  exact (invGamma_ne_zero hb' a).2 hq

/-- The real part of `arctan (x + yi)` for `x ≥ 0`. -/
noncomputable def atanRe (x y : ℝ) : ℝ := Complex.arg ⟨1 - x ^ 2 - y ^ 2, 2 * x⟩ / 2

/-- The imaginary part of `arctan (x + yi)`. -/
noncomputable def atanIm (x y : ℝ) : ℝ := Real.log ((x ^ 2 + (1 + y) ^ 2) / (x ^ 2 + (1 - y) ^ 2)) / 4

theorem irrational_atanRe {a : ℚ} (ha : a ≠ 0) (b : ℚ) : Irrational (atanRe a b) := by
  rintro ⟨q, hq⟩
  unfold atanRe at hq
  have hq2 : (((2 * q : ℚ)) : ℝ) = Complex.arg ⟨1 - (a : ℝ) ^ 2 - (b : ℝ) ^ 2, 2 * (a : ℝ)⟩ := by push_cast; linarith
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  set c : ℂ := ⟨1 - (a : ℝ) ^ 2 - (b : ℝ) ^ 2, 2 * (a : ℝ)⟩ with hc
  have hc0 : c ≠ 0 := fun h => ha' (by have := congrArg Complex.im h; simpa [hc] using this)
  have hs : Real.sin ((2 * q : ℚ) : ℝ) = 2 * a / ‖c‖ := by rw [hq2, Complex.sin_arg]
  have hn : IsAlgebraic ℚ ‖c‖ := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h := isAlgebraic_ratCast (((1 - a ^ 2 - b ^ 2) * (1 - a ^ 2 - b ^ 2) + 2 * a * (2 * a) : ℚ))
    push_cast at h
    exact h
  have h2a : IsAlgebraic ℚ (2 * (a : ℝ)) := by exact_mod_cast isAlgebraic_ratCast (2 * a)
  have h0 := eq_zero_of_isAlgebraic_sin (Or.inl (by rw [hs, div_eq_mul_inv]; exact h2a.mul hn.inv))
  rw [h0, Rat.cast_zero, Real.sin_zero, eq_comm, div_eq_zero_iff] at hs
  rcases hs with h | h
  · exact ha' (by linarith)
  · exact hc0 (norm_eq_zero.mp h)

theorem atanIm_den {x y : ℝ} (h : x ≠ 0 ∨ y ^ 2 ≠ 1) : 0 < x ^ 2 + (1 + y) ^ 2 ∧ 0 < x ^ 2 + (1 - y) ^ 2 := by
  rcases h with h | h
  · constructor <;> positivity
  · have h1 : 1 + y ≠ 0 := fun h' => h (by rw [show y = -1 by linarith]; norm_num)
    have h2 : 1 - y ≠ 0 := fun h' => h (by rw [show y = 1 by linarith]; norm_num)
    constructor <;> positivity

theorem irrational_atanIm {a b : ℚ} (hb : b ≠ 0) (h : a ≠ 0 ∨ b ^ 2 ≠ 1) : Irrational (atanIm a b) := by
  rintro ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := atanIm_den (x := a) (y := b) (h.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h))
  unfold atanIm at hq
  have hs : Real.exp ((4 * q : ℚ) : ℝ) = (a ^ 2 + (1 + b) ^ 2) / (a ^ 2 + (1 - b) ^ 2) := by
    rw [← Real.exp_log (div_pos h1 h2)]; congr 1; push_cast; linarith
  have h0 := eq_zero_of_isAlgebraic_exp (q := 4 * q)
    (by
      have h := isAlgebraic_ratCast (((a ^ 2 + (1 + b) ^ 2) / (a ^ 2 + (1 - b) ^ 2) : ℚ))
      push_cast at h
      rw [hs]; exact h)
  rw [h0, Rat.cast_zero, Real.exp_zero, eq_comm, div_eq_one_iff_eq h2.ne'] at hs
  exact hb (by have : (b : ℝ) = 0 := by linarith
               exact_mod_cast this)

/-! ### Complex functions -/

/-- `−1` for a negative number and `1` otherwise: `0` goes with the upper side of a cut. -/
noncomputable def upSign (y : ℝ) : ℝ := if y < 0 then -1 else 1

/-- **`arcsin z`**, the principal value of DLMF §4.23(ii); on the cuts, the value on the upper side. -/
noncomputable def carcsin (z : ℂ) : ℂ :=
  ⟨Real.arcsin (invBeta z.re z.im), upSign z.im * Real.arsinh (invDelta z.re z.im)⟩

/-- **`arccos z`**, the principal value of DLMF §4.23(ii); on the cuts, the value on the upper side. -/
noncomputable def carccos (z : ℂ) : ℂ :=
  ⟨Real.arccos (invBeta z.re z.im), -(upSign z.im * Real.arsinh (invDelta z.re z.im))⟩

/-- `arccos z = π/2 − arcsin z` (DLMF 4.23.16). -/
theorem carccos_eq (z : ℂ) : carccos z = ((Real.pi / 2 : ℝ) : ℂ) - carcsin z := by
  apply Complex.ext
  · simp only [carccos, carcsin, Complex.sub_re, Complex.ofReal_re]; exact Real.arccos_eq_pi_div_two_sub_arcsin _
  · simp only [carccos, carcsin, Complex.sub_im, Complex.ofReal_im]; ring

/-- `sin (arcsin z) = z`. -/
theorem sin_carcsin (z : ℂ) : Complex.sin (carcsin z) = z := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_invBeta_le_one z.re z.im)
  have e : carcsin z = (Real.arcsin (invBeta z.re z.im) : ℂ)
      + (upSign z.im * Real.arsinh (invDelta z.re z.im) : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [carcsin]
  have hg : Real.cos (Real.arcsin (invBeta z.re z.im)) = invGamma z.re z.im := by
    rw [Real.cos_arcsin, invBeta_sq, sub_sub_cancel, Real.sqrt_sq (invGamma_nonneg _ _)]
  have hc : Real.cosh (upSign z.im * Real.arsinh (invDelta z.re z.im)) = invAlpha z.re z.im := by
    unfold upSign
    split_ifs
    · rw [neg_one_mul, Real.cosh_neg, Real.cosh_arsinh]; rfl
    · rw [one_mul, Real.cosh_arsinh]; rfl
  have hs : Real.sinh (upSign z.im * Real.arsinh (invDelta z.re z.im)) = upSign z.im * invDelta z.re z.im := by
    unfold upSign
    split_ifs
    · rw [neg_one_mul, Real.sinh_neg, Real.sinh_arsinh, neg_one_mul]
    · rw [one_mul, Real.sinh_arsinh, one_mul]
  rw [e, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.sin_arcsin h1 h2, hg, hc, hs]
  have h3 := invAlpha_mul_invBeta z.re z.im
  have h4 := invDelta_mul_invGamma z.re z.im
  have h5 : upSign z.im * |z.im| = z.im := by
    unfold upSign
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h), one_mul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    linear_combination h3
  · simp only [Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    linear_combination upSign z.im * h4 + h5

/-- **The parts of `arctan z`**, for `z ≠ ±i`. -/
theorem arctan_parts {z : ℂ} (h : z.re ≠ 0 ∨ z.im ^ 2 ≠ 1) : Complex.arctan z
    = ⟨if z.re < 0 then -atanRe (-z.re) z.im else atanRe z.re z.im, atanIm z.re z.im⟩ := by
  obtain ⟨d1, d2⟩ := atanIm_den h
  set u : ℂ := 1 + z * Complex.I with hu
  set v : ℂ := 1 - z * Complex.I with hv
  have ure : u.re = 1 - z.im := by simp [hu]; ring
  have uim : u.im = z.re := by simp [hu]
  have vre : v.re = 1 + z.im := by simp [hv]
  have vim : v.im = -z.re := by simp [hv]
  have nu : Complex.normSq u = z.re ^ 2 + (1 - z.im) ^ 2 := by rw [Complex.normSq_apply, ure, uim]; ring
  have nv : Complex.normSq v = z.re ^ 2 + (1 + z.im) ^ 2 := by rw [Complex.normSq_apply, vre, vim]; ring
  have hu0 : u ≠ 0 := fun h' => by rw [h', map_zero] at nu; linarith
  have hv0 : v ≠ 0 := fun h' => by rw [h', map_zero] at nv; linarith
  have hquot : u / v = ((Complex.normSq v)⁻¹ : ℝ) * (⟨1 - z.re ^ 2 - z.im ^ 2, 2 * z.re⟩ : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ure, uim, vre, vim]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ure, uim, vre, vim]
      ring
  have harg : Complex.arg (u / v) = Complex.arg ⟨1 - z.re ^ 2 - z.im ^ 2, 2 * z.re⟩ := by
    rw [hquot, Complex.arg_ofReal_mul (inv_pos.mpr (by rw [nv]; exact d1)) _]
  have hlog : Real.log ‖u / v‖ = -(2 * atanIm z.re z.im) := by
    have e : ‖u / v‖ ^ 2 = (z.re ^ 2 + (1 - z.im) ^ 2) / (z.re ^ 2 + (1 + z.im) ^ 2) := by
      rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, nu, nv]
    have e2 : 2 * Real.log ‖u / v‖ = Real.log (‖u / v‖ ^ 2) := by rw [Real.log_pow]; push_cast; ring
    rw [e, show (z.re ^ 2 + (1 - z.im) ^ 2) / (z.re ^ 2 + (1 + z.im) ^ 2)
      = ((z.re ^ 2 + (1 + z.im) ^ 2) / (z.re ^ 2 + (1 - z.im) ^ 2))⁻¹ from (inv_div _ _).symm, Real.log_inv] at e2
    unfold atanIm
    linarith
  show -Complex.I / 2 * Complex.log (u / v) = _
  apply Complex.ext
  · have : (-Complex.I / 2 * Complex.log (u / v)).re = Complex.arg (u / v) / 2 := by
      simp [Complex.log_im]; ring
    rw [this, harg]
    dsimp only
    split_ifs with hx
    · have hne : Complex.arg ⟨1 - z.re ^ 2 - z.im ^ 2, 2 * z.re⟩ ≠ Real.pi := fun h' => by
        have := (Complex.arg_eq_pi_iff.mp h').2
        simp only at this
        linarith
      have hconj := Complex.arg_conj (⟨1 - z.re ^ 2 - z.im ^ 2, 2 * z.re⟩ : ℂ)
      rw [ite_eq_right hne] at hconj
      have e : (starRingEnd ℂ) ⟨1 - z.re ^ 2 - z.im ^ 2, 2 * z.re⟩ = ⟨1 - (-z.re) ^ 2 - z.im ^ 2, 2 * -z.re⟩ := by
        apply Complex.ext <;> simp
      rw [e] at hconj
      unfold atanRe
      rw [hconj]; ring
    · rfl
  · have : (-Complex.I / 2 * Complex.log (u / v)).im = -(Real.log ‖u / v‖ / 2) := by
      simp [Complex.log_re]; ring
    rw [this, hlog]
    ring

end Azurite
