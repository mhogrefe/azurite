/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.InvTrig
public import Azurite.AzComplexBigExpFloat.Equiv.RecipTrig
public import Azurite.AzComplexBigExpFloat.Equiv.Ln
public import Azurite.AzBigExpFloat.Equiv.Asin
public import Azurite.AzBigExpFloat.Equiv.AsinRat
public import Azurite.AzBigExpFloat.Equiv.Acos
public import Azurite.AzBigExpFloat.Equiv.AcosRat
public import Azurite.AzBigExpFloat.Equiv.Acosh
public import Azurite.AzBigExpFloat.Equiv.TanhBracket
public import Azurite.AzBigExpFloat.Equiv.Atan2

@[expose] public section

/-!
# Correct rounding of `asin z`, `acos z` and `atan z`

* `asinPrecRound_eq_liftC`, `acosPrecRound_eq_liftC`, `atanPrecRound_eq_liftC`: for **all** operands the functions are the lifts of
  the specifications `CSpec.asin`, `CSpec.acos` and `CSpec.atan`.
* `…_eq_roundC`: for a finite `z` (`z ≠ ±i` for the last one) the results are `carcsin z`, `carccos z` and `Complex.arctan z` with the two
  parts correctly rounded, independently.
* `…GaussianRatPrecRound_eq`, `…GaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational.

`Equiv/InvTrigDLMF.lean` identifies the three functions with the principal values of DLMF §4.23(ii), and on the branch cuts with the
limits from one side.
-/

namespace Azurite

/-! ### Values on the axes -/

theorem invD_zero (x : ℝ) : invD x 0 = |x ^ 2 - 1| := by
  unfold invD
  rw [show (x ^ 2 + 0 ^ 2 - 1) ^ 2 + 4 * 0 ^ 2 = (x ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem invDelta_zero_of_le {x : ℝ} (h : |x| ≤ 1) : invDelta x 0 = 0 := by
  have h2 : x ^ 2 - 1 ≤ 0 := by linarith [(sq_le_one_iff_abs_le_one x).mpr h]
  unfold invDelta
  rw [invD_zero, abs_of_nonpos h2, show (-(x ^ 2 - 1) + (x ^ 2 + 0 ^ 2 - 1)) / 2 = 0 by ring, Real.sqrt_zero]

theorem invDelta_zero_of_lt {x : ℝ} (h : 1 < |x|) : invDelta x 0 = √(x ^ 2 - 1) := by
  have h2 : 0 ≤ x ^ 2 - 1 := by linarith [(one_lt_sq_iff_one_lt_abs x).mpr h]
  unfold invDelta
  rw [invD_zero, abs_of_nonneg h2]
  congr 1; ring

theorem invBeta_zero_of_le {x : ℝ} (h : |x| ≤ 1) : invBeta x 0 = x := by
  unfold invBeta invAlpha
  rw [invDelta_zero_of_le h]; simp

theorem invBeta_zero_of_lt {x : ℝ} (h : 1 < |x|) : invBeta x 0 = if x < 0 then -1 else 1 := by
  have h2 : 0 ≤ x ^ 2 - 1 := by linarith [(one_lt_sq_iff_one_lt_abs x).mpr h]
  unfold invBeta invAlpha
  rw [invDelta_zero_of_lt h, Real.sq_sqrt h2, add_sub_cancel, Real.sqrt_sq_eq_abs]
  split_ifs with hx
  · rw [abs_of_neg hx, div_neg, div_self hx.ne]
  · have : x ≠ 0 := by rintro rfl; norm_num at h
    rw [abs_of_nonneg (not_lt.mp hx), div_self this]

theorem invBeta_zero_left (y : ℝ) : invBeta 0 y = 0 := by unfold invBeta; simp

theorem arsinh_invDelta_zero_of_lt {x : ℝ} (h : 1 < |x|) : Real.arsinh (invDelta x 0) = Real.arcosh |x| := by
  have h2 : 0 ≤ x ^ 2 - 1 := by linarith [(one_lt_sq_iff_one_lt_abs x).mpr h]
  rw [invDelta_zero_of_lt h, Real.arsinh, Real.arcosh, Real.sq_sqrt h2, add_sub_cancel, Real.sqrt_sq_eq_abs, sq_abs, add_comm]

theorem arcsin_invBeta_sign (x y : ℝ) : Real.arcsin (invBeta x y)
    = if x < 0 then -Real.arcsin |invBeta x y| else Real.arcsin |invBeta x y| := by
  have h := one_le_invAlpha x y
  split_ifs with hx
  · have : invBeta x y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le (by linarith)
    rw [abs_of_nonpos this, Real.arcsin_neg, neg_neg]
  · have : 0 ≤ invBeta x y := div_nonneg (not_lt.mp hx) (by linarith)
    rw [abs_of_nonneg this]

theorem atanIm_neg (x y : ℝ) : atanIm x (-y) = -atanIm x y := by
  unfold atanIm
  rw [show 1 + -y = 1 - y by ring, show 1 - -y = 1 + y by ring, ← neg_div, ← Real.log_inv, inv_div]

theorem atanIm_sign (x y : ℝ) : atanIm x y = if y < 0 then -atanIm x |y| else atanIm x |y| := by
  split_ifs with h
  · rw [abs_of_neg h, atanIm_neg, neg_neg]
  · rw [abs_of_nonneg (not_lt.mp h)]

theorem atanRe_zero (y : ℝ) : atanRe 0 y = if |y| ≤ 1 then 0 else Real.pi / 2 := by
  unfold atanRe
  have e : (⟨1 - 0 ^ 2 - y ^ 2, 2 * 0⟩ : ℂ) = ((1 - y ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; ring
    · rw [Complex.ofReal_im]; ring
  rw [e]
  split_ifs with h
  · rw [Complex.arg_ofReal_of_nonneg (by linarith [(sq_le_one_iff_abs_le_one y).mpr h]), zero_div]
  · rw [Complex.arg_ofReal_of_neg (by linarith [(one_lt_sq_iff_one_lt_abs y).mpr (not_le.mp h)])]

/-- The real part of `arctan z`, also at `±i`, where Mathlib's value is `0`. -/
theorem arctan_re (c : ℂ) : (Complex.arctan c).re = if c.re < 0 then -atanRe (-c.re) c.im else atanRe c.re c.im := by
  by_cases h : c.re ≠ 0 ∨ c.im ^ 2 ≠ 1
  · rw [arctan_parts h]
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    have h3 : |c.im| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, h2])
    rw [h1, ite_eq_right (lt_irrefl _), atanRe_zero, ite_eq_left h3.le]
    rcases (abs_eq zero_le_one).mp h3 with h4 | h4
    · rw [show c = Complex.I from Complex.ext (by simpa using h1) (by simpa using h4)]
      simp [Complex.arctan]
    · rw [show c = -Complex.I from Complex.ext (by simpa using h1) (by simpa using h4)]
      simp [Complex.arctan]

namespace AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Specifications -/

namespace CSpec

open Classical in
/-- The real part of `asin v`: for a value that is not finite the argument of `|b| + ai`, and `0` for `a = 0`. -/
noncomputable def asinRe (v : CVal) : Option EReal :=
  if IsFin v then some ((carcsin (val v)).re : ℝ)
  else if v.1 = some 0 then some 0
  else bind₂ Spec.atan2 v.1 (v.2.map fun b => max b (-b))

open Classical in
/-- The real part of `acos v`: for a value that is not finite the argument of `a + |b|i`, and `π/2` for `a = 0`. -/
noncomputable def acosRe (v : CVal) : Option EReal :=
  if IsFin v then some ((carccos (val v)).re : ℝ)
  else if v.1 = some 0 then some ((Real.pi / 2 : ℝ) : EReal)
  else bind₂ Spec.atan2 (v.2.map fun b => max b (-b)) v.1

open Classical in
/-- The imaginary part of `asin v`: infinite with the sign of `b` if a part is infinite. -/
noncomputable def asinIm (v : CVal) : Option EReal :=
  if IsFin v then some ((carcsin (val v)).im : ℝ)
  else if IsInf v then some (if v.2.getD 0 < 0 then ⊥ else ⊤)
  else none

open Classical in
/-- The real part of `atan v`: `±π/2` if a part is infinite and `a` is defined. -/
noncomputable def atanRe (v : CVal) : Option EReal :=
  if IsFin v then some ((Complex.arctan (val v)).re : ℝ)
  else if IsInf v ∧ v.1 ≠ none then some (((if v.1.getD 0 < 0 then -(Real.pi / 2) else Real.pi / 2 : ℝ)) : EReal)
  else none

open Classical in
/-- The imaginary part of `atan v`: `±∞` at `±i`, and `0` if a part is infinite or `b = 0`. -/
noncomputable def atanIm (v : CVal) : Option EReal :=
  if IsFin v then
    (if (val v).re = 0 ∧ (val v).im ^ 2 = 1 then some (if (val v).im < 0 then ⊥ else ⊤)
      else some ((Complex.arctan (val v)).im : ℝ))
  else if IsInf v ∨ v.2 = some 0 then some 0
  else none

/-- `asin v`. -/
noncomputable def asin (v : CVal) : CVal := (asinRe v, asinIm v)

/-- `acos v`. -/
noncomputable def acos (v : CVal) : CVal := (acosRe v, (asinIm v).map fun x => -x)

/-- `atan v`. -/
noncomputable def atan (v : CVal) : CVal := (atanRe v, atanIm v)

end CSpec

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

theorem signedBy_eq {neg : Bool} {f : RoundingMode → AzBigExpFloat × Ordering} {v : ℝ}
    (hf : ∀ m, f m = roundVal p m (some (v : EReal))) :
    signedBy neg f mode = roundVal p mode (some ((if neg then -v else v : ℝ) : EReal)) := by
  unfold signedBy negRounded
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf mode
  · simp only [↓reduceIte]; rw [hf, roundVal_neg]

theorem le_abs_one {a : AzBigExpFloat} (ha : a.isFinite = true) : le a.abs AzBigExpFloat.one = true ↔ |fval a| ≤ 1 :=
  le_eq_true_iff (toVal_abs_of_isFinite ha) toVal_one'

theorem fval_isZero {a : AzBigExpFloat} (h : a.isZero = true) : a = .zero := by cases a <;> simp_all [AzBigExpFloat.isZero]

theorem isNormal_of_finite {a : AzBigExpFloat} (ha : a.isFinite = true) (h : a.isZero = false) : a.isNormal = true := by
  cases a <;> simp_all [AzBigExpFloat.isZero, AzBigExpFloat.isFinite, AzBigExpFloat.isNormal]

theorem isNegative_finite {a : AzBigExpFloat} (ha : a.isFinite = true) : a.isNegative = true ↔ fval a < 0 := by
  cases hz : a.isZero
  · exact fval_neg_iff_isNegative (isNormal_of_finite ha hz)
  · rw [fval_isZero hz]; simp [AzBigExpFloat.isNegative, show fval .zero = 0 from rfl]

theorem fval_zero' : fval .zero = 0 := rfl

theorem piDiv2_eq (m : RoundingMode) : piDiv2PrecRound p m = roundVal p m (some ((Real.pi / 2 : ℝ) : EReal)) :=
  piDiv2PrecRound_eq_liftVal₀ p m

theorem signedPi_eq (s : Bool) : signedRound s piDiv2PrecRound p mode
    = roundVal p mode (some ((if s then Real.pi / 2 else -(Real.pi / 2) : ℝ) : EReal)) :=
  signedRound_eq (fun p _ m => piDiv2PrecRound_eq_liftVal₀ p m) s p mode

/-! ### Finite floats -/

variable {a b : AzBigExpFloat}

theorem asinReRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) : asinReRound a b p mode
    = roundVal p mode (some ((Real.arcsin (invBeta (fval a) (fval b)) : ℝ) : EReal)) := by
  unfold asinReRound
  split_ifs with h h1 h2 h3
  · rw [signedBy_eq p mode (fun m => invPartRound_eq .asinRe (invArgs_float ha hb)
      ⟨fval_normal_ne_zero h.1, fval_normal_ne_zero h.2⟩ p m), arcsin_invBeta_sign]
    simp only [isNegative_finite ha]
    rfl
  · rw [fval_isZero h1, fval_zero', invBeta_zero_left, Real.arcsin_zero, EReal.coe_zero, roundVal_zero]
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero']
    have h4 := (le_abs_one ha).mp h3
    rw [invBeta_zero_of_le h4, asinPrecRound_eq_liftVal, liftVal, toVal_of_isFinite ha, Option.bind_some, Spec.asin_coe h4]
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero']
    have h4 := not_le.mp fun h' => h3 ((le_abs_one ha).mpr h')
    rw [invBeta_zero_of_lt h4, signedPi_eq]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, isNegative_finite ha]
    by_cases hs : fval a < 0 <;> simp [hs]
  · exfalso
    have h4 := isNormal_of_finite ha (by simpa using h1)
    rw [ha, Bool.true_and] at h2
    exact h ⟨h4, isNormal_of_finite hb (by simpa using h2)⟩

theorem acosReRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) : acosReRound a b p mode
    = roundVal p mode (some ((Real.arccos (invBeta (fval a) (fval b)) : ℝ) : EReal)) := by
  unfold acosReRound
  split_ifs with h h1 h2 h3 h5
  · exact invPartRound_eq .acosRe (invArgs_float ha hb) ⟨fval_normal_ne_zero h.1, fval_normal_ne_zero h.2⟩ p mode
  · rw [fval_isZero h1, fval_zero', invBeta_zero_left, Real.arccos_zero, piDiv2_eq]
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero']
    have h4 := (le_abs_one ha).mp h3
    rw [invBeta_zero_of_le h4, acosPrecRound_eq_liftVal, liftVal, toVal_of_isFinite ha, Option.bind_some, Spec.acos_coe h4]
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero']
    have h4 := not_le.mp fun h' => h3 ((le_abs_one ha).mpr h')
    rw [invBeta_zero_of_lt h4, ite_eq_left ((isNegative_finite ha).mp h5), Real.arccos_neg_one, piPrecRound_eq_liftVal₀]
    rfl
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero']
    have h4 := not_le.mp fun h' => h3 ((le_abs_one ha).mpr h')
    rw [invBeta_zero_of_lt h4, ite_eq_right (fun h' => h5 ((isNegative_finite ha).mpr h')), Real.arccos_one, EReal.coe_zero,
      roundVal_zero]
  · exfalso
    have h4 := isNormal_of_finite ha (by simpa using h1)
    rw [ha, Bool.true_and] at h2
    exact h ⟨h4, isNormal_of_finite hb (by simpa using h2)⟩

theorem not_isInfinite {x : AzBigExpFloat} (h : x.isFinite = true) : x.isInfinite = false := by
  cases x <;> simp_all [AzBigExpFloat.isInfinite, AzBigExpFloat.isFinite]

theorem asinImRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) : asinImRound a b p mode
    = roundVal p mode (some ((upSign (fval b) * Real.arsinh (invDelta (fval a) (fval b)) : ℝ) : EReal)) := by
  unfold asinImRound
  split_ifs with h h1 h2 h3
  · rw [signedBy_eq p mode (fun m => invPartRound_eq .asinIm (invArgs_float ha hb) (fval_normal_ne_zero h.2) p m)]
    simp only [isNegative_finite hb]
    unfold upSign invVal
    split_ifs <;> simp
  · rw [not_isInfinite ha, not_isInfinite hb] at h1; exact absurd h1 (by simp)
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero', invDelta_zero_of_le ((le_abs_one ha).mp h3), Real.arsinh_zero, mul_zero, EReal.coe_zero,
      roundVal_zero]
  · rw [Bool.and_eq_true] at h2
    rw [fval_isZero h2.2, fval_zero']
    have h4 := not_le.mp fun h' => h3 ((le_abs_one ha).mpr h')
    rw [arsinh_invDelta_zero_of_lt h4, upSign, ite_eq_right (lt_irrefl _), one_mul, acoshPrecRound_eq_liftVal, liftVal,
      toVal_abs_of_isFinite ha, Option.bind_some, Spec.acosh_coe h4.le]
  · exfalso
    rw [ha, Bool.true_and] at h2
    exact h ⟨ha, isNormal_of_finite hb (by simpa using h2)⟩

theorem atanReRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) : atanReRound a b p mode
    = roundVal p mode (some (((Complex.arctan ⟨fval a, fval b⟩).re : ℝ) : EReal)) := by
  rw [arctan_re]
  dsimp only
  unfold atanReRound
  by_cases h : a.isNormal = true ∧ b.isFinite = true
  · rw [dite_eq_left h, signedBy_eq p mode (fun m => invPartRound_eq .atanRe (invArgs_float ha hb) (fval_normal_ne_zero h.1) p m)]
    simp only [isNegative_finite ha]
    unfold invVal
    dsimp only
    split_ifs with h1
    · rw [abs_of_neg h1]
    · rw [abs_of_nonneg (not_lt.mp h1)]
  · have hz : a.isZero = true := by
      by_contra hc
      exact h ⟨isNormal_of_finite ha (by simpa using hc), hb⟩
    rw [dite_eq_right h, not_isInfinite ha, not_isInfinite hb, hz, hb, fval_isZero hz, fval_zero', ite_eq_right (lt_irrefl _),
      atanRe_zero]
    simp only [Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true, le_abs_one hb]
    split_ifs with h1
    · rw [EReal.coe_zero, roundVal_zero]
    · rw [piDiv2_eq]

theorem atanImRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) : atanImRound a b p mode
    = roundVal p mode (if fval a = 0 ∧ fval b ^ 2 = 1 then some (if fval b < 0 then ⊥ else ⊤)
      else some (((Complex.arctan ⟨fval a, fval b⟩).im : ℝ) : EReal)) := by
  have hpole : (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = true ↔ fval a = 0 ∧ fval b ^ 2 = 1 := by
    have h1 : a.isZero = true ↔ fval a = 0 := by
      refine ⟨fun h => by rw [fval_isZero h]; rfl, fun h => ?_⟩
      by_contra hc
      exact fval_normal_ne_zero (isNormal_of_finite ha (by simpa using hc)) h
    have h2 : eqIEEE b.abs AzBigExpFloat.one = true ↔ |fval b| = 1 := by
      unfold eqIEEE
      rw [partialCompare_eq, toVal_abs_of_isFinite hb, toVal_one']
      simp
    rw [Bool.and_eq_true, h1, h2, ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]
  unfold atanImRound
  by_cases hp : fval a = 0 ∧ fval b ^ 2 = 1
  · have hbn : b.isNormal = true := isNormal_of_finite hb (by
      by_contra hc
      have h1 := hp.2
      have h2 : b.isZero = true := by simpa using hc
      rw [fval_isZero h2, fval_zero'] at h1
      norm_num at h1)
    have hbz : b.isZero = false := by cases b <;> simp_all [AzBigExpFloat.isZero, AzBigExpFloat.isNormal]
    rw [dite_eq_right (fun h => by have := hpole.mpr hp; rw [h.2.2] at this; exact absurd this (by simp)), ite_eq_left hp,
      not_isInfinite ha, not_isInfinite hb, hbz, ha, hbn]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
    by_cases hs : fval b < 0
    · rw [(isNegative_finite hb).mpr hs, ite_eq_left hs]; exact (roundVal_inf p mode false).symm
    · rw [show b.isNegative = false by simpa using fun h => hs ((isNegative_finite hb).mp h), ite_eq_right hs]
      exact (roundVal_inf p mode true).symm
  · have hp' : (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false := by simpa using fun h => hp (hpole.mp h)
    have hor : (⟨fval a, fval b⟩ : ℂ).re ≠ 0 ∨ (⟨fval a, fval b⟩ : ℂ).im ^ 2 ≠ 1 := by
      by_cases h : fval a = 0
      · exact Or.inr fun h' => hp ⟨h, h'⟩
      · exact Or.inl h
    rw [ite_eq_right hp, arctan_parts hor]
    dsimp only
    by_cases h : a.isFinite = true ∧ b.isNormal = true ∧ (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false
    · rw [dite_eq_left h, signedBy_eq p mode (fun m => invPartRound_eq .atanIm (invArgs_float ha hb) (invOk_atanIm h.1 h.2.1 h.2.2) p m),
        atanIm_sign]
      simp only [isNegative_finite hb]
      rfl
    · have hz : b.isZero = true := by
        by_contra hc
        exact h ⟨ha, isNormal_of_finite hb (by simpa using hc), hp'⟩
      rw [dite_eq_right h, hz, Bool.or_true, ite_eq_left rfl, fval_isZero hz, fval_zero']
      have : atanIm (fval a) 0 = 0 := by have := atanIm_neg (fval a) 0; rw [neg_zero] at this; linarith
      rw [this, EReal.coe_zero, roundVal_zero]

/-! ### All floats -/

theorem finite_parts (a b : AzBigExpFloat) : CSpec.IsFin (a.toVal, b.toVal) ↔ a.isFinite = true ∧ b.isFinite = true := by
  rw [← isFinite_iff ⟨a, b⟩]; exact isFin_toCVal ⟨a, b⟩

theorem val_parts (ha : a.isFinite = true) (hb : b.isFinite = true) : CSpec.val (a.toVal, b.toVal) = ⟨fval a, fval b⟩ := by
  unfold CSpec.val
  rw [toVal_of_isFinite ha, toVal_of_isFinite hb]
  rfl

theorem asinReRound_eq (a b : AzBigExpFloat) : asinReRound a b p mode = roundVal p mode (CSpec.asinRe (a.toVal, b.toVal)) := by
  unfold CSpec.asinRe
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf), val_parts hf.1 hf.2, asinReRound_finite p mode hf.1 hf.2]; rfl
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold asinReRound
    rw [dite_eq_right (fun h => hf ⟨((isNormal_iff_isFinite_ne_zero a).mp h.1).1, ((isNormal_iff_isFinite_ne_zero b).mp h.2).1⟩)]
    have hs : (a.isFinite && b.isZero) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨hc.1, by rw [fval_isZero hc.2]; rfl⟩
    rw [hs, ite_eq_right Bool.false_ne_true, atan2PrecRound_eq_liftVal₂, liftVal₂, toVal_abs]
    rcases kinds a with ⟨a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, -, a3, a2⟩ | ⟨-, a1, -, -, a2⟩ <;> rw [a1]
    · dsimp only; rw [a2, ite_eq_left rfl, ite_eq_left rfl, roundVal_zero]
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by rcases a2 with h | h <;> dsimp only <;> rw [h] <;> simp)]; rfl
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by dsimp only; rw [a2, Option.some.injEq]; exact_mod_cast a3)]; rfl
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by dsimp only; rw [a2]; simp)]; rfl

theorem acosReRound_eq (a b : AzBigExpFloat) : acosReRound a b p mode = roundVal p mode (CSpec.acosRe (a.toVal, b.toVal)) := by
  unfold CSpec.acosRe
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf), val_parts hf.1 hf.2, acosReRound_finite p mode hf.1 hf.2]; rfl
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold acosReRound
    rw [dite_eq_right (fun h => hf ⟨((isNormal_iff_isFinite_ne_zero a).mp h.1).1, ((isNormal_iff_isFinite_ne_zero b).mp h.2).1⟩)]
    have hs : (a.isFinite && b.isZero) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨hc.1, by rw [fval_isZero hc.2]; rfl⟩
    rw [hs, ite_eq_right Bool.false_ne_true, atan2PrecRound_eq_liftVal₂, liftVal₂, toVal_abs]
    rcases kinds a with ⟨a1, a2⟩ | ⟨-, a1, a2⟩ | ⟨-, a1, -, a3, a2⟩ | ⟨-, a1, -, -, a2⟩ <;> rw [a1]
    · dsimp only; rw [a2, ite_eq_left rfl, ite_eq_left rfl, piDiv2_eq]
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by rcases a2 with h | h <;> dsimp only <;> rw [h] <;> simp)]; rfl
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by dsimp only; rw [a2, Option.some.injEq]; exact_mod_cast a3)]; rfl
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right (by dsimp only; rw [a2]; simp)]; rfl

theorem isInf_parts (a b : AzBigExpFloat) : CSpec.IsInf (a.toVal, b.toVal) ↔ (a.isInfinite || b.isInfinite) = true := by
  unfold CSpec.IsInf
  dsimp only
  rw [Bool.or_eq_true, isInfinite_iff, isInfinite_iff]

theorem getD_neg (x : AzBigExpFloat) : x.toVal.getD 0 < 0 ↔ x.isNegative = true := by
  cases x with
  | nan => simp [AzBigExpFloat.isNegative]
  | infinity s => cases s <;> simp [AzBigExpFloat.isNegative]
  | zero => simp [AzBigExpFloat.isNegative]
  | finite s e q m hv => rw [isNegative_iff (toVal_finite s e q m hv), toVal_finite]; rfl

theorem not_normal_of {a b : AzBigExpFloat} (hf : ¬ (a.isFinite = true ∧ b.isFinite = true)) :
    ¬ (a.isFinite = true ∧ b.isNormal = true) := fun h => hf ⟨h.1, ((isNormal_iff_isFinite_ne_zero b).mp h.2).1⟩

theorem asinImRound_eq (a b : AzBigExpFloat) : asinImRound a b p mode = roundVal p mode (CSpec.asinIm (a.toVal, b.toVal)) := by
  unfold CSpec.asinIm
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf), val_parts hf.1 hf.2, asinImRound_finite p mode hf.1 hf.2]; rfl
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold asinImRound
    rw [dite_eq_right (not_normal_of hf)]
    simp only [isInf_parts, getD_neg]
    have hs : (a.isFinite && b.isZero) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨hc.1, by rw [fval_isZero hc.2]; rfl⟩
    rw [hs, ite_eq_right Bool.false_ne_true]
    split_ifs with h1 h2
    · rw [h2]; exact (roundVal_inf p mode false).symm
    · rw [show b.isNegative = false by simpa using h2]; exact (roundVal_inf p mode true).symm
    · rfl

theorem atanReRound_eq (a b : AzBigExpFloat) : atanReRound a b p mode = roundVal p mode (CSpec.atanRe (a.toVal, b.toVal)) := by
  unfold CSpec.atanRe
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf), val_parts hf.1 hf.2, atanReRound_finite p mode hf.1 hf.2]
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold atanReRound
    rw [dite_eq_right (fun h => hf ⟨((isNormal_iff_isFinite_ne_zero a).mp h.1).1, h.2⟩)]
    have hs : (a.isZero && b.isFinite) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨by rw [fval_isZero hc.1]; rfl, hc.2⟩
    have hc : (a.isInfinite || (!a.isNaN && b.isInfinite)) = true ↔ CSpec.IsInf (a.toVal, b.toVal) ∧ a.toVal ≠ none := by
      rw [isInf_parts]
      cases a <;> simp [AzBigExpFloat.isInfinite, AzBigExpFloat.isNaN]
    rw [hs, ite_eq_right Bool.false_ne_true]
    simp only [getD_neg]
    by_cases h1 : (a.isInfinite || (!a.isNaN && b.isInfinite)) = true
    · rw [ite_eq_left h1, ite_eq_left (hc.mp h1), signedPi_eq]
      cases a.isNegative <;> rfl
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hc.mpr h))]; rfl

theorem atanImRound_eq (a b : AzBigExpFloat) : atanImRound a b p mode = roundVal p mode (CSpec.atanIm (a.toVal, b.toVal)) := by
  unfold CSpec.atanIm
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf), val_parts hf.1 hf.2, atanImRound_finite p mode hf.1 hf.2]
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold atanImRound
    have hn := not_normal_of hf
    have hs : (a.isFinite && b.isNormal) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hn hc
    have hz : b.isZero = true ↔ b.toVal = some 0 := by
      rcases kinds b with ⟨b1, b2⟩ | ⟨-, b1, b2⟩ | ⟨-, b1, -, b3, b2⟩ | ⟨-, b1, -, -, b2⟩
      · simp [b1, b2]
      · rcases b2 with h | h <;> simp [b1, h]
      · rw [b1, b2, Option.some.injEq]; simp [b3]
      · simp [b1, b2]
    rw [dite_eq_right (fun h => hn ⟨h.1, h.2.1⟩), hs, ite_eq_right Bool.false_ne_true]
    simp only [isInf_parts, ← hz, ← Bool.or_eq_true]
    split_ifs with h1
    · rw [roundVal_zero]
    · rfl

/-- **`asin z`** is the lift of `CSpec.asin`, for all operands. -/
theorem asinPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    asinPrecRound z pRe pIm mRe mIm = liftC CSpec.asin z pRe pIm mRe mIm := by
  unfold asinPrecRound liftC CSpec.asin roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinReRound_eq, asinImRound_eq]
  rfl

/-- **`acos z`** is the lift of `CSpec.acos`, for all operands. -/
theorem acosPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    acosPrecRound z pRe pIm mRe mIm = liftC CSpec.acos z pRe pIm mRe mIm := by
  unfold acosPrecRound liftC CSpec.acos roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), acosReRound_eq, asinImRound_eq, roundVal_map_neg]
  rfl

/-- **`atan z`** is the lift of `CSpec.atan`, for all operands. -/
theorem atanPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    atanPrecRound z pRe pIm mRe mIm = liftC CSpec.atan z pRe pIm mRe mIm := by
  unfold atanPrecRound liftC CSpec.atan roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), atanReRound_eq, atanImRound_eq]
  rfl

theorem asin_ofComplex (c : ℂ) : CSpec.asin (CVal.ofComplex c) = CVal.ofComplex (carcsin c) := by
  unfold CSpec.asin CSpec.asinRe CSpec.asinIm
  rw [ite_eq_left (CSpec.isFin_ofComplex c), ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex]
  rfl

theorem acos_ofComplex (c : ℂ) : CSpec.acos (CVal.ofComplex c) = CVal.ofComplex (carccos c) := by
  unfold CSpec.acos CSpec.acosRe CSpec.asinIm
  rw [ite_eq_left (CSpec.isFin_ofComplex c), ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex, Option.map_some, ← EReal.coe_neg]
  rfl

theorem atan_ofComplex {c : ℂ} (h1 : c ≠ Complex.I) (h2 : c ≠ -Complex.I) :
    CSpec.atan (CVal.ofComplex c) = CVal.ofComplex (Complex.arctan c) := by
  unfold CSpec.atan CSpec.atanRe CSpec.atanIm
  rw [ite_eq_left (CSpec.isFin_ofComplex c), ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex, ite_eq_right]
  · rfl
  · rintro ⟨h3, h4⟩
    rcases mul_self_eq_one_iff.mp ((sq _).symm.trans h4) with h | h
    · exact h1 (Complex.ext (by simpa using h3) (by simpa using h))
    · exact h2 (Complex.ext (by simpa using h3) (by simpa using h))

variable {z : AzComplexBigExpFloat}

/-- **`asin z` is correctly rounded** for a finite `z`. -/
theorem asinPrecRound_eq_roundC (hz : z.isFinite = true) :
    asinPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carcsin (toComplex z)) := by
  rw [asinPrecRound_eq_liftC, liftC_finite (g := carcsin) hz (asin_ofComplex _)]

/-- **`acos z` is correctly rounded** for a finite `z`. -/
theorem acosPrecRound_eq_roundC (hz : z.isFinite = true) :
    acosPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccos (toComplex z)) := by
  rw [acosPrecRound_eq_liftC, liftC_finite (g := carccos) hz (acos_ofComplex _)]

/-- **`atan z` is correctly rounded** for a finite `z ≠ ±i`. -/
theorem atanPrecRound_eq_roundC (hz : z.isFinite = true) (h1 : toComplex z ≠ Complex.I) (h2 : toComplex z ≠ -Complex.I) :
    atanPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.arctan (toComplex z)) := by
  rw [atanPrecRound_eq_liftC, liftC_finite (g := Complex.arctan) hz (atan_ofComplex h1 h2)]

/-! ### Gaussian rationals -/

variable (w : AzGaussianRat)

theorem invRatRound_eq (k : InvKind) (h : InvOk k w.toComplex.re w.toComplex.im) (m : RoundingMode) :
    invRatRound k w h p m = roundVal p m (some ((invVal k w.toComplex.re w.toComplex.im : ℝ) : EReal)) :=
  invPartRound_eq k (invArgs_rat w) h p m

theorem toRat_num_zero {q : AzRat} (h : q.num = 0) : ((AzRat.toRat q : ℚ) : ℝ) = 0 := by
  exact (AzRat.toRat_eq_zero_iff q).mpr h

theorem not_sign_iff (q : AzRat) : (!q.sign) = true ↔ ((AzRat.toRat q : ℚ) : ℝ) < 0 := by
  by_cases h : q.num = 0
  · rw [toRat_num_zero h, q.zero_sign h]; simp
  · exact toRat_neg_iff q h

theorem sign_of_not_neg {q : AzRat} (h : ¬ ((AzRat.toRat q : ℚ) : ℝ) < 0) : q.sign = true := by
  have := not_sign_iff q
  cases hs : q.sign
  · rw [hs] at this; exact absurd (this.mp rfl) h
  · rfl

theorem asinRatReRound_eq : asinRatReRound w p mode
    = roundVal p mode (some (((carcsin w.toComplex).re : ℝ) : EReal)) := by
  have hr : w.toComplex.re = ((AzRat.toRat w.re : ℚ) : ℝ) := rfl
  have hi : w.toComplex.im = ((AzRat.toRat w.im : ℚ) : ℝ) := rfl
  unfold asinRatReRound carcsin
  dsimp only
  split_ifs with ha hb h1
  · rw [hr, toRat_num_zero ha, invBeta_zero_left, Real.arcsin_zero, EReal.coe_zero, roundVal_zero]
  · have h4 := (abs_toRat_le_one_iff w.re).mp h1
    rw [hi, toRat_num_zero hb, hr, invBeta_zero_of_le h4, asinRatPrecRound_eq, Spec.asin_coe h4]
  · have h4 := not_le.mp fun h' => h1 ((abs_toRat_le_one_iff w.re).mpr h')
    rw [hi, toRat_num_zero hb, hr, invBeta_zero_of_lt h4, signedPi_eq]
    have := not_sign_iff w.re
    by_cases hs : ((AzRat.toRat w.re : ℚ) : ℝ) < 0
    · rw [show w.re.sign = false by simpa using this.mpr hs, ite_eq_left hs, Real.arcsin_neg_one]; rfl
    · rw [sign_of_not_neg hs, ite_eq_right hs, Real.arcsin_one]; rfl
  · refine (signedBy_eq p mode (invRatRound_eq p w .asinRe _)).trans ?_
    rw [arcsin_invBeta_sign]
    simp only [not_sign_iff]
    rfl

theorem acosRatReRound_eq : acosRatReRound w p mode
    = roundVal p mode (some (((carccos w.toComplex).re : ℝ) : EReal)) := by
  have hr : w.toComplex.re = ((AzRat.toRat w.re : ℚ) : ℝ) := rfl
  have hi : w.toComplex.im = ((AzRat.toRat w.im : ℚ) : ℝ) := rfl
  have hsg := not_sign_iff w.re
  unfold acosRatReRound carccos
  dsimp only
  split_ifs with ha hb h1 hs
  · rw [hr, toRat_num_zero ha, invBeta_zero_left, Real.arccos_zero, piDiv2_eq]
  · have h4 := (abs_toRat_le_one_iff w.re).mp h1
    rw [hi, toRat_num_zero hb, hr, invBeta_zero_of_le h4, acosRatPrecRound_eq, Spec.acos_coe h4]
  · have h4 := not_le.mp fun h' => h1 ((abs_toRat_le_one_iff w.re).mpr h')
    rw [hi, toRat_num_zero hb, hr, invBeta_zero_of_lt h4, ite_eq_right (fun h => by have := hsg.mpr h; rw [hs] at this; exact absurd this (by simp)),
      Real.arccos_one, EReal.coe_zero, roundVal_zero]
  · have h4 := not_le.mp fun h' => h1 ((abs_toRat_le_one_iff w.re).mpr h')
    rw [hi, toRat_num_zero hb, hr, invBeta_zero_of_lt h4, ite_eq_left (hsg.mp (by simpa using hs)), Real.arccos_neg_one,
      piPrecRound_eq_liftVal₀]
    rfl
  · exact invRatRound_eq p w .acosRe _ mode

theorem asinRatImRound_eq : asinRatImRound w p mode
    = roundVal p mode (some (((carcsin w.toComplex).im : ℝ) : EReal)) := by
  have hr : w.toComplex.re = ((AzRat.toRat w.re : ℚ) : ℝ) := rfl
  have hi : w.toComplex.im = ((AzRat.toRat w.im : ℚ) : ℝ) := rfl
  unfold asinRatImRound carcsin
  dsimp only
  split_ifs with hb h1
  · rw [hi, toRat_num_zero hb, hr, invDelta_zero_of_le ((abs_toRat_le_one_iff w.re).mp h1), Real.arsinh_zero, mul_zero,
      EReal.coe_zero, roundVal_zero]
  · have h4 := not_le.mp fun h' => h1 ((abs_toRat_le_one_iff w.re).mpr h')
    have habs : ((AzRat.toRat w.re.abs : ℚ) : ℝ) = |((AzRat.toRat w.re : ℚ) : ℝ)| := by
      rw [AzRat.toRat_abs, Rat.cast_abs]
    rw [hi, toRat_num_zero hb, hr, arsinh_invDelta_zero_of_lt h4, upSign, ite_eq_right (lt_irrefl _), one_mul, acoshRatPrecRound_eq,
      habs, Spec.acosh_coe h4.le]
  · refine (signedBy_eq p mode (invRatRound_eq p w .asinIm _)).trans ?_
    simp only [not_sign_iff]
    rw [← hi]
    unfold upSign invVal
    split_ifs <;> simp

theorem atanRatReRound_eq : atanRatReRound w p mode
    = roundVal p mode (some (((Complex.arctan w.toComplex).re : ℝ) : EReal)) := by
  have hr : w.toComplex.re = ((AzRat.toRat w.re : ℚ) : ℝ) := rfl
  have hi : w.toComplex.im = ((AzRat.toRat w.im : ℚ) : ℝ) := rfl
  rw [arctan_re]
  unfold atanRatReRound
  by_cases ha : w.re.num = 0
  · rw [dite_eq_left ha, hr, toRat_num_zero ha, ite_eq_right (lt_irrefl _), atanRe_zero, hi]
    simp only [abs_toRat_le_one_iff]
    split_ifs
    · rw [EReal.coe_zero, roundVal_zero]
    · rw [piDiv2_eq]
  · rw [dite_eq_right ha]
    refine (signedBy_eq p mode (invRatRound_eq p w .atanRe _)).trans ?_
    simp only [not_sign_iff]
    rw [← hr]
    unfold invVal
    dsimp only
    split_ifs with h1
    · rw [abs_of_neg h1]
    · rw [abs_of_nonneg (not_lt.mp h1)]

theorem atanRatImRound_eq : atanRatImRound w p mode = roundVal p mode (CSpec.atanIm (CVal.ofComplex w.toComplex)) := by
  have hr : w.toComplex.re = ((AzRat.toRat w.re : ℚ) : ℝ) := rfl
  have hi : w.toComplex.im = ((AzRat.toRat w.im : ℚ) : ℝ) := rfl
  have hsg := not_sign_iff w.im
  unfold CSpec.atanIm
  rw [ite_eq_left (CSpec.isFin_ofComplex _), CSpec.val_ofComplex]
  unfold atanRatImRound
  by_cases hb : w.im.num = 0
  · have h0 : w.toComplex.im = 0 := toRat_num_zero hb
    rw [dite_eq_left hb, h0, ite_eq_right (fun h => by have := h.2; norm_num at this),
      arctan_parts (Or.inr (by rw [h0]; norm_num))]
    dsimp only
    have : atanIm w.toComplex.re 0 = 0 := by have := atanIm_neg w.toComplex.re 0; rw [neg_zero] at this; linarith
    rw [h0, this, EReal.coe_zero, roundVal_zero]
  rw [dite_eq_right hb]
  by_cases h : w.re.num = 0 ∧ w.im.num = w.im.den
  · have h1 : w.toComplex.re = 0 ∧ w.toComplex.im ^ 2 = 1 :=
      ⟨toRat_num_zero h.1, by rw [← sq_abs, hi, (abs_toRat_eq_one_iff w.im).mpr h.2, one_pow]⟩
    rw [dite_eq_left h, ite_eq_left h1, hi]
    by_cases hs : ((AzRat.toRat w.im : ℚ) : ℝ) < 0
    · rw [show w.im.sign = false by simpa using hsg.mpr hs, ite_eq_left hs]; exact (roundVal_inf p mode false).symm
    · rw [sign_of_not_neg hs, ite_eq_right hs]
      exact (roundVal_inf p mode true).symm
  · have hk := invOk_atanRatIm hb h
    rw [dite_eq_right h, ite_eq_right (fun h' => hk.2.elim (· h'.1) (· h'.2)), arctan_parts hk.2]
    refine (signedBy_eq p mode (invRatRound_eq p w .atanIm hk)).trans ?_
    dsimp only
    rw [atanIm_sign]
    simp only [not_sign_iff]
    rfl

/-- **`asin w` is correctly rounded** for a Gaussian rational `w`. -/
theorem asinGaussianRatPrecRound_eq_roundC : asinGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (carcsin w.toComplex) := by
  unfold asinGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinRatReRound_eq, asinRatImRound_eq, roundC_eq]

/-- **`acos w` is correctly rounded** for a Gaussian rational `w`. -/
theorem acosGaussianRatPrecRound_eq_roundC : acosGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (carccos w.toComplex) := by
  unfold acosGaussianRatPrecRound negRounded
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), acosRatReRound_eq, asinRatImRound_eq, roundC_eq, ← roundVal_neg]
  rfl

/-- **`atan w`** is the rounding of `CSpec.atan`, for all Gaussian rationals `w`. -/
theorem atanGaussianRatPrecRound_eq : atanGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.atan (CVal.ofComplex w.toComplex)) := by
  unfold atanGaussianRatPrecRound roundCVal CSpec.atan
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), atanRatReRound_eq, atanRatImRound_eq]
  unfold CSpec.atanRe
  rw [ite_eq_left (CSpec.isFin_ofComplex _), CSpec.val_ofComplex]

/-- **`atan w` is correctly rounded** for a Gaussian rational `w ≠ ±i`. -/
theorem atanGaussianRatPrecRound_eq_roundC (h1 : w.toComplex ≠ Complex.I) (h2 : w.toComplex ≠ -Complex.I) :
    atanGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.arctan w.toComplex) := by
  rw [atanGaussianRatPrecRound_eq, atan_ofComplex h1 h2, roundC]

end

end AzComplexBigExpFloat

end Azurite
