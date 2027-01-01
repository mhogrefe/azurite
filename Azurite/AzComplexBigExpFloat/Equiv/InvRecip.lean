/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.InvRecip
public import Azurite.AzComplexBigExpFloat.Equiv.InvHyp
public import Azurite.AzBigExpFloat.Equiv.Acsc
public import Azurite.AzBigExpFloat.Equiv.Asec
public import Azurite.AzBigExpFloat.Equiv.Asech

@[expose] public section

/-!
# Correct rounding of `acsc z`, `asec z`, `acot z`, `acsch z`, `asech z` and `acoth z`

* `…PrecRound_eq_liftC`: for **all** operands the functions are the lifts of the specifications `CSpec.acsc`, …, `CSpec.acoth`.
* `…PrecRound_eq_roundC`: for a finite `z ≠ 0` (`z ≠ ±i` for `acot`, `z ≠ ±1` for `acoth`) the results are `carccsc z`, `carcsec z`,
  `carccot z`, `carccsch z`, `carcsech z` and `carccoth z` with the two parts correctly rounded, independently.
* `…GaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational, and `…GaussianRatPrecRound_zero` at `0`.

`Equiv/InvRecipDLMF.lean` identifies the six functions with the principal values of the DLMF, and on the branch cuts with the limits from
one side.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- The real part of `asin` at `v/|v|²`: `0` if a part of `v` is infinite or the real part is `0`, undefined at `0`. -/
noncomputable def rAsinRe (v : CVal) : Option EReal :=
  if IsFin v then (if val v = 0 then none else some ((carcsin (recipC (val v))).re : ℝ))
  else if IsInf v ∨ v.1 = some 0 then some 0 else none

open Classical in
/-- The real part of `acos` at `v/|v|²`: `π/2` if a part of `v` is infinite or the real part is `0`, undefined at `0`. -/
noncomputable def rAcosRe (v : CVal) : Option EReal :=
  if IsFin v then (if val v = 0 then none else some ((carccos (recipC (val v))).re : ℝ))
  else if IsInf v ∨ v.1 = some 0 then some ((Real.pi / 2 : ℝ) : EReal) else none

open Classical in
/-- The imaginary part of `asin` at `v/|v|²`: `0` if a part of `v` is infinite, and `+∞` at `0`. -/
noncomputable def rAsinIm (v : CVal) : Option EReal :=
  if IsFin v then (if val v = 0 then some ⊤ else some ((carcsin (recipC (val v))).im : ℝ))
  else if IsInf v then some 0 else none

open Classical in
/-- The real part of `atan` at `v/|v|²`: `0` if a part of `v` is infinite, and `π/2` at `0`. -/
noncomputable def rAtanRe (v : CVal) : Option EReal :=
  if IsFin v then (if val v = 0 then some ((Real.pi / 2 : ℝ) : EReal) else some ((Complex.arctan (recipC (val v))).re : ℝ))
  else if IsInf v then some 0 else none

open Classical in
/-- The imaginary part of `atan` at `v/|v|²`: `±∞` at `±i`, and `0` if a part of `v` is infinite or the imaginary part is `0`. -/
noncomputable def rAtanIm (v : CVal) : Option EReal :=
  if IsFin v then
    (if (val v).re = 0 ∧ (val v).im ^ 2 = 1 then some (if (val v).im < 0 then ⊥ else ⊤)
      else some ((Complex.arctan (recipC (val v))).im : ℝ))
  else if IsInf v ∨ v.2 = some 0 then some 0 else none

open Classical in
/-- `acsc v`. -/
noncomputable def acsc (v : CVal) : CVal :=
  if v = CVal.ofComplex 0 then (some ((Real.pi / 2 : ℝ) : EReal), some ⊥)
  else (rAsinRe v, (rAsinIm v).map fun x => -x)

open Classical in
/-- `asec v`. -/
noncomputable def asec (v : CVal) : CVal :=
  if v = CVal.ofComplex 0 then (some 0, some ⊤)
  else (rAcosRe v, rAsinIm v)

/-- `acot v`. -/
noncomputable def acot (v : CVal) : CVal := (rAtanRe v, (rAtanIm v).map fun x => -x)

open Classical in
/-- `acsch v`. -/
noncomputable def acsch (v : CVal) : CVal :=
  if v = CVal.ofComplex 0 then (none, none)
  else (rAsinIm (v.2, v.1), (rAsinRe (v.2, v.1)).map fun x => -x)

/-- `acoth v`. -/
noncomputable def acoth (v : CVal) : CVal := (rAtanIm (v.2, v.1), (rAtanRe (v.2, v.1)).map fun x => -x)

open Classical in
/-- `asech v`. -/
noncomputable def asech (v : CVal) : CVal :=
  if v = CVal.ofComplex 0 then (some ⊤, some 0)
  else (rAsinIm (v.1, v.2.map fun b => max b (-b)), if v.2.getD 0 < 0 then rAcosRe v else (rAcosRe v).map fun x => -x)

end CSpec

/-! ### The parts for finite floats -/

section

variable (p : ℕ) [NeZero p] (mode : RoundingMode) {a b : AzBigExpFloat}

theorem recipC_real (x : ℝ) : recipC ⟨x, 0⟩ = ⟨x⁻¹, 0⟩ := by
  apply Complex.ext
  · rw [recipC_re]; dsimp only
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · field_simp; ring
  · rw [recipC_im]; simp

theorem recipC_imag (y : ℝ) : recipC ⟨0, y⟩ = ⟨0, y⁻¹⟩ := by
  apply Complex.ext
  · rw [recipC_re]; simp
  · rw [recipC_im]; dsimp only
    rcases eq_or_ne y 0 with rfl | h
    · simp
    · field_simp; ring

theorem recipC_re_neg_iff (x y : ℝ) : (recipC ⟨x, y⟩).re < 0 ↔ x < 0 := by
  rw [recipC_re]
  dsimp only
  constructor
  · intro h; by_contra hc; exact absurd h (not_lt.mpr (div_nonneg (not_lt.mp hc) (by positivity)))
  · intro h; have h1 := h.ne; have : 0 < x ^ 2 := by positivity
    exact div_neg_of_neg_of_pos h (by positivity)

theorem recipC_im_neg_iff (x y : ℝ) : (recipC ⟨x, y⟩).im < 0 ↔ y < 0 := by
  rw [recipC_im]
  dsimp only
  constructor
  · intro h; by_contra hc; exact absurd h (not_lt.mpr (div_nonneg (not_lt.mp hc) (by positivity)))
  · intro h; have h1 := h.ne; have : 0 < y ^ 2 := by positivity
    exact div_neg_of_neg_of_pos h (by positivity)

theorem one_le_abs (ha : a.isFinite = true) : le AzBigExpFloat.one a.abs = true ↔ 1 ≤ |fval a| :=
  le_eq_true_iff toVal_one' (toVal_abs_of_isFinite ha)

theorem abs_inv_le_one {x : ℝ} (hx : x ≠ 0) : |x⁻¹| ≤ 1 ↔ 1 ≤ |x| := by
  rw [abs_inv]; exact inv_le_one₀ (abs_pos.mpr hx)

/-- The cases of two finite floats, not both `0`. -/
theorem finite_cases (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    (a.isNormal = true ∧ b.isNormal = true) ∨ (a = .zero ∧ b.isNormal = true) ∨ (a.isNormal = true ∧ b = .zero) := by
  cases h1 : a.isZero
  · cases h2 : b.isZero
    · exact Or.inl ⟨isNormal_of_finite ha h1, isNormal_of_finite hb h2⟩
    · exact Or.inr (Or.inr ⟨isNormal_of_finite ha h1, fval_isZero h2⟩)
  · cases h2 : b.isZero
    · exact Or.inr (Or.inl ⟨fval_isZero h1, isNormal_of_finite hb h2⟩)
    · rw [fval_isZero h1, fval_isZero h2] at h0; exact absurd h0 (by simp [fval_zero'])

theorem isZero_of_isNormal {x : AzBigExpFloat} (h : x.isNormal = true) : x.isZero = false := by
  cases x <;> simp_all [AzBigExpFloat.isZero, AzBigExpFloat.isNormal]

theorem cond_zero_left (h : b.isNormal = true) :
    (AzBigExpFloat.zero.isInfinite || b.isInfinite || (AzBigExpFloat.zero.isZero && !b.isZero)) = true := by
  rw [isZero_of_isNormal h]; cases b.isInfinite <;> rfl

theorem cond_zero_right (h : a.isNormal = true) :
    ¬ (a.isInfinite || AzBigExpFloat.zero.isInfinite || (a.isZero && !AzBigExpFloat.zero.isZero)) = true := by
  rw [isZero_of_isNormal h, not_isInfinite (finite_of_normal h)]; exact Bool.false_ne_true

theorem cond_isInfinite (ha : a.isFinite = true) (hb : b.isFinite = true) : ¬ (a.isInfinite || b.isInfinite) = true := by
  rw [not_isInfinite ha, not_isInfinite hb]; exact Bool.false_ne_true

theorem atanIm_zero (x : ℝ) : atanIm x 0 = 0 := by
  have := atanIm_neg x 0; rw [neg_zero] at this; linarith

theorem recipAsinReRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    recipAsinReRound a b p mode = roundVal p mode (some (((carcsin (recipC ⟨fval a, fval b⟩)).re : ℝ) : EReal)) := by
  show _ = roundVal p mode (some ((Real.arcsin (invBeta _ _) : ℝ) : EReal))
  unfold recipAsinReRound
  rcases finite_cases ha hb h0 with h | ⟨rfl, h⟩ | ⟨h, rfl⟩
  · rw [dite_eq_left h, signedBy_eq p mode (fun m => invPartRound_eq .asinRe (invArgs_recip ha hb h0)
      ⟨recip_re_ne_zero (fval_normal_ne_zero h.1) _, recip_im_ne_zero _ (fval_normal_ne_zero h.2)⟩ p m), arcsin_invBeta_sign]
    simp only [isNegative_finite ha, recipC_re_neg_iff]
    rfl
  · rw [dite_eq_right (by simp [AzBigExpFloat.isNormal]), ite_eq_left (cond_zero_left h), fval_zero',
      recipC_imag, invBeta_zero_left, Real.arcsin_zero, EReal.coe_zero, roundVal_zero]
  · have hx := fval_normal_ne_zero h
    rw [dite_eq_right (by simp [AzBigExpFloat.isNormal]), ite_eq_right (cond_zero_right h),
      ite_eq_left (by simp [h, AzBigExpFloat.isZero]), fval_zero', recipC_real]
    dsimp only
    split_ifs with h1
    · have h2 := (one_le_abs ha).mp h1
      rw [invBeta_zero_of_le ((abs_inv_le_one hx).mpr h2), acscPrecRound_eq_liftVal, liftVal, toVal_of_isFinite ha, Option.bind_some,
        Spec.acsc_coe h2]
    · have h2 := not_le.mp fun h' => h1 ((one_le_abs ha).mpr ((abs_inv_le_one hx).mp h'))
      rw [invBeta_zero_of_lt h2, signedPi_eq]
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, isNegative_finite ha, inv_lt_zero]
      by_cases hs : fval a < 0 <;> simp [hs]

theorem recipAcosReRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    recipAcosReRound a b p mode = roundVal p mode (some (((carccos (recipC ⟨fval a, fval b⟩)).re : ℝ) : EReal)) := by
  show _ = roundVal p mode (some ((Real.arccos (invBeta _ _) : ℝ) : EReal))
  unfold recipAcosReRound
  rcases finite_cases ha hb h0 with h | ⟨rfl, h⟩ | ⟨h, rfl⟩
  · rw [dite_eq_left h]
    exact invPartRound_eq .acosRe (invArgs_recip ha hb h0)
      ⟨recip_re_ne_zero (fval_normal_ne_zero h.1) _, recip_im_ne_zero _ (fval_normal_ne_zero h.2)⟩ p mode
  · rw [dite_eq_right (by simp [AzBigExpFloat.isNormal]), ite_eq_left (cond_zero_left h), fval_zero',
      recipC_imag, invBeta_zero_left, Real.arccos_zero, piDiv2_eq]
  · have hx := fval_normal_ne_zero h
    rw [dite_eq_right (by simp [AzBigExpFloat.isNormal]), ite_eq_right (cond_zero_right h),
      ite_eq_left (by simp [h, AzBigExpFloat.isZero]), fval_zero', recipC_real]
    dsimp only
    split_ifs with h1 h3
    · have h2 := (one_le_abs ha).mp h1
      rw [invBeta_zero_of_le ((abs_inv_le_one hx).mpr h2), asecPrecRound_eq_liftVal, liftVal, toVal_of_isFinite ha, Option.bind_some,
        Spec.asec_coe h2]
    · have h2 := not_le.mp fun h' => h1 ((one_le_abs ha).mpr ((abs_inv_le_one hx).mp h'))
      rw [invBeta_zero_of_lt h2, ite_eq_left (inv_lt_zero.mpr ((isNegative_finite ha).mp h3)), Real.arccos_neg_one, piPrecRound_eq_liftVal₀]
      rfl
    · have h2 := not_le.mp fun h' => h1 ((one_le_abs ha).mpr ((abs_inv_le_one hx).mp h'))
      rw [invBeta_zero_of_lt h2, ite_eq_right (fun h' => h3 ((isNegative_finite ha).mpr (inv_lt_zero.mp h'))), Real.arccos_one,
        EReal.coe_zero, roundVal_zero]

theorem recipAsinImRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    recipAsinImRound a b p mode = roundVal p mode (some (((carcsin (recipC ⟨fval a, fval b⟩)).im : ℝ) : EReal)) := by
  show _ = roundVal p mode (some ((upSign _ * Real.arsinh (invDelta _ _) : ℝ) : EReal))
  unfold recipAsinImRound
  by_cases h : b.isNormal = true
  · rw [dite_eq_left ⟨ha, h⟩, signedBy_eq p mode (fun m => invPartRound_eq .asinIm (invArgs_recip ha hb h0)
      (recip_im_ne_zero _ (fval_normal_ne_zero h)) p m)]
    simp only [isNegative_finite hb]
    unfold upSign invVal
    simp only [recipC_im_neg_iff]
    split_ifs <;> simp
  · obtain ⟨h1, rfl⟩ : a.isNormal = true ∧ b = .zero := by
      rcases finite_cases ha hb h0 with h' | h' | h'
      exacts [absurd h'.2 h, absurd h'.2 h, h']
    have hx := fval_normal_ne_zero h1
    rw [dite_eq_right (fun h' => h h'.2), ite_eq_right (cond_isInfinite ha hb),
      ite_eq_right (by simp [isZero_of_isNormal h1]), ite_eq_left (by simp [h1, AzBigExpFloat.isZero]), fval_zero', recipC_real]
    dsimp only
    split_ifs with h2
    · rw [invDelta_zero_of_le ((abs_inv_le_one hx).mpr ((one_le_abs ha).mp h2)), Real.arsinh_zero, mul_zero, EReal.coe_zero, roundVal_zero]
    · have h3 := not_le.mp fun h' => h2 ((one_le_abs ha).mpr ((abs_inv_le_one hx).mp h'))
      rw [arsinh_invDelta_zero_of_lt h3, upSign, ite_eq_right (lt_irrefl _), one_mul, asechPrecRound_eq_liftVal, liftVal,
        toVal_abs_of_isFinite ha, Option.bind_some, Spec.asech_coe (abs_ne_zero.mpr hx), ← abs_inv, Spec.acosh_coe h3.le]

theorem recipAtanReRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    recipAtanReRound a b p mode = roundVal p mode (some (((Complex.arctan (recipC ⟨fval a, fval b⟩)).re : ℝ) : EReal)) := by
  rw [arctan_re]
  unfold recipAtanReRound
  by_cases h : a.isNormal = true
  · rw [dite_eq_left ⟨h, hb⟩, signedBy_eq p mode (fun m => invPartRound_eq .atanRe (invArgs_recip ha hb h0)
      (recip_re_ne_zero (fval_normal_ne_zero h) _) p m)]
    simp only [isNegative_finite ha, recipC_re_neg_iff]
    unfold invVal
    dsimp only
    split_ifs with h1
    · rw [abs_of_neg ((recipC_re_neg_iff _ _).mpr h1)]
    · rw [abs_of_nonneg (not_lt.mp fun h' => h1 ((recipC_re_neg_iff _ _).mp h'))]
  · obtain ⟨rfl, h1⟩ : a = .zero ∧ b.isNormal = true := by
      rcases finite_cases ha hb h0 with h' | h' | h'
      exacts [absurd h'.1 h, h', absurd h'.1 h]
    have hy := fval_normal_ne_zero h1
    rw [dite_eq_right (fun h' => h h'.1), ite_eq_right (cond_isInfinite ha hb),
      ite_eq_left (by simp [hb, AzBigExpFloat.isZero]), fval_zero', recipC_imag]
    dsimp only
    rw [ite_eq_right (lt_irrefl _), atanRe_zero]
    split_ifs with h2 h3 h3
    · rw [EReal.coe_zero, roundVal_zero]
    · exact absurd ((abs_inv_le_one hy).mpr ((one_le_abs hb).mp h2)) h3
    · exact absurd ((one_le_abs hb).mpr ((abs_inv_le_one hy).mp h3)) h2
    · rw [piDiv2_eq]

theorem recipAtanImRound_finite (ha : a.isFinite = true) (hb : b.isFinite = true) : recipAtanImRound a b p mode
    = roundVal p mode (if fval a = 0 ∧ fval b ^ 2 = 1 then some (if fval b < 0 then ⊥ else ⊤)
      else some (((Complex.arctan (recipC ⟨fval a, fval b⟩)).im : ℝ) : EReal)) := by
  have hz : a.isZero = true ↔ fval a = 0 := isZero_iff_fval ha
  have hone : eqIEEE b.abs AzBigExpFloat.one = true ↔ fval b ^ 2 = 1 := by
    rw [abs_one_of_eqIEEE hb, ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]
  unfold recipAtanImRound
  by_cases h : b.isNormal = true
  · by_cases hp : (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = true
    · rw [dite_eq_right (fun h' => by rw [hp] at h'; exact absurd h'.2.2 (by simp)),
        ite_eq_right (by simp [not_isInfinite ha, not_isInfinite hb, isZero_of_isNormal h]), ite_eq_left (by simp [ha, h])]
      rw [Bool.and_eq_true, hz, hone] at hp
      rw [ite_eq_left hp]
      simp only [← isNegative_finite hb]
      cases b.isNegative
      · exact (roundVal_inf p mode true).symm
      · exact (roundVal_inf p mode false).symm
    · have hp' : (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false := by simpa using hp
      have hk := invOk_recipAtanIm ha h hp'
      rw [ite_eq_right (c := fval a = 0 ∧ fval b ^ 2 = 1) (fun h' => hp (by rw [Bool.and_eq_true, hz, hone]; exact h')),
        dite_eq_left ⟨ha, h, hp'⟩, signedBy_eq p mode (fun m => invPartRound_eq .atanIm
        (invArgs_recip ha hb (Or.inr (fval_normal_ne_zero h))) hk p m), arctan_parts hk.2]
      simp only [isNegative_finite hb]
      unfold invVal
      dsimp only
      congr 4
      split_ifs with h1
      · rw [abs_of_neg ((recipC_im_neg_iff _ _).mpr h1), atanIm_neg, neg_neg]
      · rw [abs_of_nonneg (not_lt.mp fun h' => h1 ((recipC_im_neg_iff _ _).mp h'))]
  · have hbz : b = .zero := by
      cases h1 : b.isZero
      · exact absurd (isNormal_of_finite hb h1) h
      · exact fval_isZero h1
    subst hbz
    rw [dite_eq_right (fun h' => h h'.2.1), ite_eq_left (by simp [AzBigExpFloat.isZero]), fval_zero',
      ite_eq_right (by norm_num), recipC_real, arctan_parts (Or.inr (by norm_num))]
    simp only [atanIm_zero]
    rw [EReal.coe_zero, roundVal_zero]

/-! ### The parts for all floats -/

theorem val_eq_zero (ha : a.isFinite = true) (hb : b.isFinite = true) :
    CSpec.val (a.toVal, b.toVal) = 0 ↔ ¬ (fval a ≠ 0 ∨ fval b ≠ 0) := by
  rw [val_parts ha hb, not_or, not_not, not_not]
  exact ⟨fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩, fun h => Complex.ext h.1 h.2⟩

theorem zero_parts (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : ¬ (fval a ≠ 0 ∨ fval b ≠ 0)) : a = .zero ∧ b = .zero := by
  rw [not_or, not_not, not_not] at h0
  exact ⟨fval_isZero ((isZero_iff_fval ha).mpr h0.1), fval_isZero ((isZero_iff_fval hb).mpr h0.2)⟩

/-- For two floats that are not both finite. -/
theorem nonfinite_conds (hf : ¬ (a.isFinite = true ∧ b.isFinite = true)) :
    (a.isInfinite || b.isInfinite || (a.isZero && !b.isZero)) = true ↔ CSpec.IsInf (a.toVal, b.toVal) ∨ a.toVal = some 0 := by
  rw [Bool.or_eq_true, ← isInf_parts, ← isZero_iff_toVal, Bool.and_eq_true]
  refine or_congr_right ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  cases h1 : b.isZero
  · rfl
  · exact absurd ⟨by rw [fval_isZero h]; rfl, by rw [fval_isZero h1]; rfl⟩ hf

theorem not_normal_zero (hf : ¬ (a.isFinite = true ∧ b.isFinite = true)) : (a.isNormal && b.isZero) = false := by
  by_contra hc
  rw [Bool.not_eq_false, Bool.and_eq_true] at hc
  exact hf ⟨finite_of_normal hc.1, by rw [fval_isZero hc.2]; rfl⟩

theorem recipAsinReRound_eq (a b : AzBigExpFloat) : recipAsinReRound a b p mode = roundVal p mode (CSpec.rAsinRe (a.toVal, b.toVal)) := by
  unfold CSpec.rAsinRe
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf)]
    by_cases h0 : fval a ≠ 0 ∨ fval b ≠ 0
    · rw [ite_eq_right (fun h => (val_eq_zero hf.1 hf.2).mp h h0), val_parts hf.1 hf.2, recipAsinReRound_finite p mode hf.1 hf.2 h0]
    · rw [ite_eq_left ((val_eq_zero hf.1 hf.2).mpr h0)]
      obtain ⟨rfl, rfl⟩ := zero_parts hf.1 hf.2 h0
      rfl
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold recipAsinReRound
    rw [dite_eq_right (fun h => hf ⟨finite_of_normal h.1, finite_of_normal h.2⟩), not_normal_zero hf]
    by_cases h : (a.isInfinite || b.isInfinite || (a.isZero && !b.isZero)) = true
    · rw [ite_eq_left h, ite_eq_left ((nonfinite_conds hf).mp h), roundVal_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((nonfinite_conds hf).mpr h'))]; rfl

theorem recipAcosReRound_eq (a b : AzBigExpFloat) : recipAcosReRound a b p mode = roundVal p mode (CSpec.rAcosRe (a.toVal, b.toVal)) := by
  unfold CSpec.rAcosRe
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf)]
    by_cases h0 : fval a ≠ 0 ∨ fval b ≠ 0
    · rw [ite_eq_right (fun h => (val_eq_zero hf.1 hf.2).mp h h0), val_parts hf.1 hf.2, recipAcosReRound_finite p mode hf.1 hf.2 h0]
    · rw [ite_eq_left ((val_eq_zero hf.1 hf.2).mpr h0)]
      obtain ⟨rfl, rfl⟩ := zero_parts hf.1 hf.2 h0
      rfl
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold recipAcosReRound
    rw [dite_eq_right (fun h => hf ⟨finite_of_normal h.1, finite_of_normal h.2⟩), not_normal_zero hf]
    by_cases h : (a.isInfinite || b.isInfinite || (a.isZero && !b.isZero)) = true
    · rw [ite_eq_left h, ite_eq_left ((nonfinite_conds hf).mp h), piDiv2_eq]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((nonfinite_conds hf).mpr h'))]; rfl

theorem recipAsinImRound_eq (a b : AzBigExpFloat) : recipAsinImRound a b p mode = roundVal p mode (CSpec.rAsinIm (a.toVal, b.toVal)) := by
  unfold CSpec.rAsinIm
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf)]
    by_cases h0 : fval a ≠ 0 ∨ fval b ≠ 0
    · rw [ite_eq_right (fun h => (val_eq_zero hf.1 hf.2).mp h h0), val_parts hf.1 hf.2, recipAsinImRound_finite p mode hf.1 hf.2 h0]
    · rw [ite_eq_left ((val_eq_zero hf.1 hf.2).mpr h0)]
      obtain ⟨rfl, rfl⟩ := zero_parts hf.1 hf.2 h0
      exact (roundVal_inf p mode true).symm
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    have hz : (a.isZero && b.isZero) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨by rw [fval_isZero hc.1]; rfl, by rw [fval_isZero hc.2]; rfl⟩
    unfold recipAsinImRound
    rw [dite_eq_right (fun h => hf ⟨h.1, finite_of_normal h.2⟩), not_normal_zero hf, hz]
    by_cases h : (a.isInfinite || b.isInfinite) = true
    · rw [ite_eq_left h, ite_eq_left ((isInf_parts a b).mpr h), roundVal_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isInf_parts a b).mp h'))]; rfl

theorem recipAtanReRound_eq (a b : AzBigExpFloat) : recipAtanReRound a b p mode = roundVal p mode (CSpec.rAtanRe (a.toVal, b.toVal)) := by
  unfold CSpec.rAtanRe
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf)]
    by_cases h0 : fval a ≠ 0 ∨ fval b ≠ 0
    · rw [ite_eq_right (fun h => (val_eq_zero hf.1 hf.2).mp h h0), val_parts hf.1 hf.2, recipAtanReRound_finite p mode hf.1 hf.2 h0]
    · rw [ite_eq_left ((val_eq_zero hf.1 hf.2).mpr h0)]
      obtain ⟨rfl, rfl⟩ := zero_parts hf.1 hf.2 h0
      have h1 : ¬ le AzBigExpFloat.one (AzBigExpFloat.zero).abs = true := fun h => by
        have := (one_le_abs (a := .zero) rfl).mp h
        rw [fval_zero', abs_zero] at this; linarith
      unfold recipAtanReRound
      rw [dite_eq_right (by simp [AzBigExpFloat.isNormal]), ite_eq_right (by simp [AzBigExpFloat.isInfinite]),
        ite_eq_left (by simp [AzBigExpFloat.isZero, AzBigExpFloat.isFinite]), ite_eq_right h1, piDiv2_eq]
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    have hz : (a.isZero && b.isFinite) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨by rw [fval_isZero hc.1]; rfl, hc.2⟩
    unfold recipAtanReRound
    rw [dite_eq_right (fun h => hf ⟨finite_of_normal h.1, h.2⟩), hz]
    by_cases h : (a.isInfinite || b.isInfinite) = true
    · rw [ite_eq_left h, ite_eq_left ((isInf_parts a b).mpr h), roundVal_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isInf_parts a b).mp h'))]; rfl

theorem recipAtanImRound_eq (a b : AzBigExpFloat) : recipAtanImRound a b p mode = roundVal p mode (CSpec.rAtanIm (a.toVal, b.toVal)) := by
  unfold CSpec.rAtanIm
  by_cases hf : a.isFinite = true ∧ b.isFinite = true
  · rw [ite_eq_left ((finite_parts a b).mpr hf), val_parts hf.1 hf.2, recipAtanImRound_finite p mode hf.1 hf.2]
  · rw [ite_eq_right (fun h => hf ((finite_parts a b).mp h))]
    unfold recipAtanImRound
    have hn : (a.isFinite && b.isNormal) = false := by
      by_contra hc
      rw [Bool.not_eq_false, Bool.and_eq_true] at hc
      exact hf ⟨hc.1, finite_of_normal hc.2⟩
    have hc : (a.isInfinite || b.isInfinite || b.isZero) = true ↔ CSpec.IsInf (a.toVal, b.toVal) ∨ b.toVal = some 0 := by
      rw [Bool.or_eq_true, ← isInf_parts, ← isZero_iff_toVal]
    rw [dite_eq_right (fun h => hf ⟨h.1, finite_of_normal h.2.1⟩), hn]
    by_cases h : (a.isInfinite || b.isInfinite || b.isZero) = true
    · rw [ite_eq_left h, ite_eq_left (hc.mp h), roundVal_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.mpr h'))]; rfl

theorem asechImRound_eq (a b : AzBigExpFloat) : asechImRound a b p mode = roundVal p mode
    (if b.toVal.getD 0 < 0 then CSpec.rAcosRe (a.toVal, b.toVal) else (CSpec.rAcosRe (a.toVal, b.toVal)).map fun x => -x) := by
  unfold asechImRound signedBy negRounded
  by_cases h : b.isNegative = true
  · rw [ite_eq_right (by simp [h]), ite_eq_left ((isNegative_iff_getD b).mp h), recipAcosReRound_eq]
  · rw [ite_eq_left (by simpa using h), ite_eq_right (fun h' => h ((isNegative_iff_getD b).mpr h')), recipAcosReRound_eq,
      roundVal_map_neg]

end

/-! ### Complex numbers -/

section

variable {c : ℂ}

theorem rParts_ofComplex (h0 : c ≠ 0) : CSpec.rAsinRe (CVal.ofComplex c) = some (((carcsin (recipC c)).re : ℝ) : EReal) ∧
    CSpec.rAcosRe (CVal.ofComplex c) = some (((carccos (recipC c)).re : ℝ) : EReal) ∧
    CSpec.rAsinIm (CVal.ofComplex c) = some (((carcsin (recipC c)).im : ℝ) : EReal) ∧
    CSpec.rAtanRe (CVal.ofComplex c) = some (((Complex.arctan (recipC c)).re : ℝ) : EReal) := by
  unfold CSpec.rAsinRe CSpec.rAcosRe CSpec.rAsinIm CSpec.rAtanRe
  simp only [ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex, ite_eq_right h0, and_self]

theorem rAtanIm_ofComplex (h1 : c ≠ Complex.I) (h2 : c ≠ -Complex.I) :
    CSpec.rAtanIm (CVal.ofComplex c) = some (((Complex.arctan (recipC c)).im : ℝ) : EReal) := by
  unfold CSpec.rAtanIm
  rw [ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex, ite_eq_right]
  rintro ⟨h3, h4⟩
  rcases mul_self_eq_one_iff.mp (show c.im * c.im = 1 by rw [← sq, h4]) with h | h
  · exact h1 (Complex.ext (by simp [h3]) (by simp [h]))
  · exact h2 (Complex.ext (by simp [h3]) (by simp [h]))

theorem swapC_ne_zero (h0 : c ≠ 0) : swapC c ≠ 0 := fun h => h0 (by rw [← swapC_swapC c, h]; rfl)

theorem acsc_ofComplex (h0 : c ≠ 0) : CSpec.acsc (CVal.ofComplex c) = CVal.ofComplex (carccsc c) := by
  obtain ⟨h1, -, h3, -⟩ := rParts_ofComplex h0
  unfold CSpec.acsc
  rw [ite_eq_right (fun h => h0 (CSpec.ofComplex_injective h))]
  rw [h1, h3, Option.map_some, ← EReal.coe_neg]; rfl

theorem asec_ofComplex (h0 : c ≠ 0) : CSpec.asec (CVal.ofComplex c) = CVal.ofComplex (carcsec c) := by
  obtain ⟨-, h2, h3, -⟩ := rParts_ofComplex h0
  unfold CSpec.asec
  rw [ite_eq_right (fun h => h0 (CSpec.ofComplex_injective h))]
  rw [h2, h3]
  refine Prod.ext rfl ?_
  show _ = some ((-(-(upSign (recipC c).im * Real.arsinh (invDelta (recipC c).re (recipC c).im))) : ℝ) : EReal)
  rw [neg_neg]; rfl

theorem acot_ofComplex (h0 : c ≠ 0) (h1 : c ≠ Complex.I) (h2 : c ≠ -Complex.I) :
    CSpec.acot (CVal.ofComplex c) = CVal.ofComplex (carccot c) := by
  obtain ⟨-, -, -, h4⟩ := rParts_ofComplex h0
  unfold CSpec.acot
  rw [h4, rAtanIm_ofComplex h1 h2, Option.map_some, ← EReal.coe_neg]; rfl

theorem acsch_ofComplex (h0 : c ≠ 0) : CSpec.acsch (CVal.ofComplex c) = CVal.ofComplex (carccsch c) := by
  obtain ⟨h1, -, h3, -⟩ := rParts_ofComplex (swapC_ne_zero h0)
  unfold CSpec.acsch
  rw [ite_eq_right (fun h => h0 (CSpec.ofComplex_injective h))]
  rw [CSpec.swap_ofComplex, h1, h3, Option.map_some, ← EReal.coe_neg, recipC_swapC]; rfl

theorem acoth_ofComplex (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ -1) : CSpec.acoth (CVal.ofComplex c) = CVal.ofComplex (carccoth c) := by
  obtain ⟨-, -, -, h4⟩ := rParts_ofComplex (swapC_ne_zero h0)
  have h5 := rAtanIm_ofComplex (c := swapC c)
    (fun h => h1 (by rw [← swapC_swapC c, h]; apply Complex.ext <;> simp [swapC]))
    (fun h => h2 (by rw [← swapC_swapC c, h]; apply Complex.ext <;> simp [swapC]))
  unfold CSpec.acoth
  rw [CSpec.swap_ofComplex, h4, h5, Option.map_some, ← EReal.coe_neg, recipC_swapC]; rfl

theorem asech_ofComplex (h0 : c ≠ 0) : CSpec.asech (CVal.ofComplex c) = CVal.ofComplex (carcsech c) := by
  obtain ⟨-, h2, -, -⟩ := rParts_ofComplex h0
  have e : ((CVal.ofComplex c).1, (CVal.ofComplex c).2.map fun b => max b (-b)) = CVal.ofComplex ⟨c.re, |c.im|⟩ := by
    unfold CVal.ofComplex
    refine Prod.ext rfl ?_
    show some (max ((c.im : ℝ) : EReal) (-((c.im : ℝ) : EReal))) = _
    rw [← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max]; rfl
  have h0' : (⟨c.re, |c.im|⟩ : ℂ) ≠ 0 := fun h =>
    h0 (Complex.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))
  obtain ⟨-, -, h3, -⟩ := rParts_ofComplex h0'
  have e2 : recipC ⟨c.re, |c.im|⟩ = ⟨(recipC c).re, |(recipC c).im|⟩ := by
    apply Complex.ext
    · rw [recipC_re]; dsimp only; rw [recipC_re, sq_abs]
    · rw [recipC_im]; dsimp only; rw [recipC_im, sq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ c.re ^ 2 + c.im ^ 2)]
  have hs : (CVal.ofComplex c).2.getD 0 < 0 ↔ c.im < 0 := by
    show ((c.im : ℝ) : EReal) < 0 ↔ _
    exact_mod_cast Iff.rfl
  unfold CSpec.asech
  rw [ite_eq_right (fun h => h0 (CSpec.ofComplex_injective h))]
  rw [e, h2, h3, e2, carcsin_abs_im]
  refine Prod.ext rfl ?_
  dsimp only
  simp only [hs]
  show _ = some ((-(upSign (recipC c).im * Real.arccos (invBeta (recipC c).re (recipC c).im)) : ℝ) : EReal)
  have hi := recipC_im_neg_iff c.re c.im
  unfold upSign
  simp only [show recipC ⟨c.re, c.im⟩ = recipC c from rfl] at hi
  simp only [hi]
  split_ifs
  · rw [neg_one_mul, neg_neg]; rfl
  · rw [one_mul, Option.map_some, ← EReal.coe_neg]; rfl

end

/-! ### The functions -/

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem roundVal_inf_top (p : ℕ) [NeZero p] (m : RoundingMode) : roundVal p m (some ⊤) = (.infinity true, .eq) := roundVal_inf p m true

theorem roundVal_inf_bot (p : ℕ) [NeZero p] (m : RoundingMode) : roundVal p m (some ⊥) = (.infinity false, .eq) := roundVal_inf p m false

theorem conjRound_roundC (c : ℂ) : conjRound (roundC pRe pIm mRe (-mIm) c) = roundC pRe pIm mRe mIm ((starRingEnd ℂ) c) := by
  rw [roundC_eq, roundC_eq, Complex.conj_re, Complex.conj_im, roundVal_neg]
  rfl

theorem toComplex_recipRat (w : AzGaussianRat) : (recipRat w).toComplex = recipC w.toComplex := by
  unfold recipRat recipC; rw [toComplex_conj, toComplex_inv, map_inv₀]

/-- **`acsc z`** is the lift of `CSpec.acsc`, for all operands. -/
theorem acscPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    acscPrecRound z pRe pIm mRe mIm = liftC CSpec.acsc z pRe pIm mRe mIm := by
  unfold acscPrecRound liftC roundCVal CSpec.acsc
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  by_cases h : z.isZero = true
  · rw [ite_eq_left h, ite_eq_left ((isZero_iff z).mp h)]
    rw [piDiv2_eq, ← roundVal_inf_bot pIm mIm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isZero_iff z).mpr h')), recipAsinReRound_eq, recipAsinImRound_eq, roundVal_map_neg]
    rfl

/-- **`acsc z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem acscPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    acscPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccsc (toComplex z)) := by
  rw [acscPrecRound_eq_liftC, liftC_finite (g := carccsc) hz (acsc_ofComplex h0)]

/-- **`acsc w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem acscGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) :
    acscGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccsc w.toComplex) := by
  unfold acscGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, asinGaussianRatPrecRound_eq_roundC, conjRound_roundC,
    toComplex_recipRat]
  rfl

/-- **`asec z`** is the lift of `CSpec.asec`, for all operands. -/
theorem asecPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    asecPrecRound z pRe pIm mRe mIm = liftC CSpec.asec z pRe pIm mRe mIm := by
  unfold asecPrecRound liftC roundCVal CSpec.asec
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  by_cases h : z.isZero = true
  · rw [ite_eq_left h, ite_eq_left ((isZero_iff z).mp h)]
    rw [← roundVal_zero pRe mRe, ← roundVal_inf_top pIm mIm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isZero_iff z).mpr h')), recipAcosReRound_eq, recipAsinImRound_eq]
    rfl

/-- **`asec z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem asecPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    asecPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carcsec (toComplex z)) := by
  rw [asecPrecRound_eq_liftC, liftC_finite (g := carcsec) hz (asec_ofComplex h0)]

/-- **`asec w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem asecGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) :
    asecGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carcsec w.toComplex) := by
  unfold asecGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, acosGaussianRatPrecRound_eq_roundC, conjRound_roundC,
    toComplex_recipRat]
  rfl

/-- **`acot z`** is the lift of `CSpec.acot`, for all operands. -/
theorem acotPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    acotPrecRound z pRe pIm mRe mIm = liftC CSpec.acot z pRe pIm mRe mIm := by
  unfold acotPrecRound liftC roundCVal
  unfold CSpec.acot
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipAtanReRound_eq, recipAtanImRound_eq, roundVal_map_neg]
  rfl

/-- **`acot z` is correctly rounded** for a finite `z ≠ 0`, `z ≠ ±i`. -/
theorem acotPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) (h1 : toComplex z ≠ Complex.I) (h2 : toComplex z ≠ -Complex.I) :
    acotPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccot (toComplex z)) := by
  rw [acotPrecRound_eq_liftC, liftC_finite (g := carccot) hz (acot_ofComplex h0 h1 h2)]

/-- **`acot w` is correctly rounded** for a Gaussian rational `w ≠ 0`, `w ≠ ±i`. -/
theorem acotGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) (h1 : w.toComplex ≠ Complex.I) (h2 : w.toComplex ≠ -Complex.I) :
    acotGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccot w.toComplex) := by
  have k1 : (recipRat w).toComplex ≠ Complex.I := fun h => h1 (by
    rw [toComplex_recipRat] at h
    rw [← inv_inv w.toComplex, ← conj_recipC w.toComplex, h, Complex.conj_I, inv_neg, Complex.inv_I, neg_neg])
  have k2 : (recipRat w).toComplex ≠ -Complex.I := fun h => h2 (by
    rw [toComplex_recipRat] at h
    rw [← inv_inv w.toComplex, ← conj_recipC w.toComplex, h, map_neg, Complex.conj_I, neg_neg, Complex.inv_I])
  unfold acotGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, atanGaussianRatPrecRound_eq_roundC _ _ _ _ _ k1 k2, conjRound_roundC,
    toComplex_recipRat]
  rfl

/-- **`acsch z`** is the lift of `CSpec.acsch`, for all operands. -/
theorem acschPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    acschPrecRound z pRe pIm mRe mIm = liftC CSpec.acsch z pRe pIm mRe mIm := by
  unfold acschPrecRound liftC roundCVal CSpec.acsch
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  by_cases h : z.isZero = true
  · rw [ite_eq_left h, ite_eq_left ((isZero_iff z).mp h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isZero_iff z).mpr h')), recipAsinReRound_eq, recipAsinImRound_eq, roundVal_map_neg]
    rfl

/-- **`acsch z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem acschPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    acschPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccsch (toComplex z)) := by
  rw [acschPrecRound_eq_liftC, liftC_finite (g := carccsch) hz (acsch_ofComplex h0)]

/-- **`acsch w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem acschGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) :
    acschGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccsch w.toComplex) := by
  unfold acschGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, asinhGaussianRatPrecRound_eq_roundC, conjRound_roundC,
    toComplex_recipRat]
  rfl

/-- **`asech z`** is the lift of `CSpec.asech`, for all operands. -/
theorem asechPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    asechPrecRound z pRe pIm mRe mIm = liftC CSpec.asech z pRe pIm mRe mIm := by
  unfold asechPrecRound liftC roundCVal CSpec.asech
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  by_cases h : z.isZero = true
  · rw [ite_eq_left h, ite_eq_left ((isZero_iff z).mp h)]
    rw [← roundVal_inf_top pRe mRe, ← roundVal_zero pIm mIm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isZero_iff z).mpr h')), asechImRound_eq, recipAsinImRound_eq, toVal_abs]
    rfl

/-- **`asech z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem asechPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    asechPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carcsech (toComplex z)) := by
  rw [asechPrecRound_eq_liftC, liftC_finite (g := carcsech) hz (asech_ofComplex h0)]

/-- **`asech w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem asechGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) :
    asechGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carcsech w.toComplex) := by
  unfold asechGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, acoshGaussianRatPrecRound_eq_roundC, conjRound_roundC,
    toComplex_recipRat]
  rfl

/-- **`acoth z`** is the lift of `CSpec.acoth`, for all operands. -/
theorem acothPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    acothPrecRound z pRe pIm mRe mIm = liftC CSpec.acoth z pRe pIm mRe mIm := by
  unfold acothPrecRound liftC roundCVal
  unfold CSpec.acoth
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipAtanReRound_eq, recipAtanImRound_eq, roundVal_map_neg]
  rfl

/-- **`acoth z` is correctly rounded** for a finite `z ≠ 0`, `z ≠ ±1`. -/
theorem acothPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) (h1 : toComplex z ≠ 1) (h2 : toComplex z ≠ -1) :
    acothPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccoth (toComplex z)) := by
  rw [acothPrecRound_eq_liftC, liftC_finite (g := carccoth) hz (acoth_ofComplex h0 h1 h2)]

/-- **`acoth w` is correctly rounded** for a Gaussian rational `w ≠ 0`, `w ≠ ±1`. -/
theorem acothGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) (h1 : w.toComplex ≠ 1) (h2 : w.toComplex ≠ -1) :
    acothGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccoth w.toComplex) := by
  have k1 : (recipRat w).toComplex ≠ 1 := fun h => h1 (by
    rw [toComplex_recipRat] at h
    rw [← inv_inv w.toComplex, ← conj_recipC w.toComplex, h, map_one, inv_one])
  have k2 : (recipRat w).toComplex ≠ -1 := fun h => h2 (by
    rw [toComplex_recipRat] at h
    rw [← inv_inv w.toComplex, ← conj_recipC w.toComplex, h, map_neg, map_one, inv_neg, inv_one])
  unfold acothGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, atanhGaussianRatPrecRound_eq_roundC _ _ _ _ _ k1 k2, conjRound_roundC,
    toComplex_recipRat]
  rfl

/-- The values at the Gaussian rational `0`. -/
theorem gaussianRat_zero :
    acscGaussianRatPrecRound 0 pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (some ((Real.pi / 2 : ℝ) : EReal), some ⊥) ∧
    asecGaussianRatPrecRound 0 pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (some 0, some ⊤) ∧
    acotGaussianRatPrecRound 0 pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (some ((Real.pi / 2 : ℝ) : EReal), some 0) ∧
    acschGaussianRatPrecRound 0 pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (none, none) ∧
    asechGaussianRatPrecRound 0 pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (some ⊤, some 0) ∧
    acothGaussianRatPrecRound 0 pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (some 0, some ((-(Real.pi / 2) : ℝ) : EReal)) := by
  have h : ¬ (pRe = 0 ∨ pIm = 0) := not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩
  have ht : ∀ (p : ℕ) [NeZero p] (m : RoundingMode), roundVal p m (some ⊤) = (.infinity true, .eq) := fun p _ m => roundVal_inf p m true
  have hb : ∀ (p : ℕ) [NeZero p] (m : RoundingMode), roundVal p m (some ⊥) = (.infinity false, .eq) := fun p _ m => roundVal_inf p m false
  unfold roundCVal
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold acscGaussianRatPrecRound; rw [ite_eq_right h, ite_eq_left rfl, hb, piDiv2_eq]
  · unfold asecGaussianRatPrecRound; rw [ite_eq_right h, ite_eq_left rfl, ht, roundVal_zero]
  · unfold acotGaussianRatPrecRound; rw [ite_eq_right h, ite_eq_left rfl, piDiv2_eq, roundVal_zero]
  · unfold acschGaussianRatPrecRound; rw [ite_eq_right h, ite_eq_left rfl]; rfl
  · unfold asechGaussianRatPrecRound; rw [ite_eq_right h, ite_eq_left rfl, ht, roundVal_zero]
  · unfold acothGaussianRatPrecRound; rw [ite_eq_right h, ite_eq_left rfl, piDiv2_eq, roundVal_zero, roundVal_neg]; rfl

end

end Azurite.AzComplexBigExpFloat
