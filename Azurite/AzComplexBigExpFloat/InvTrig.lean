/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.InvTrigParts
public import Azurite.AzComplexBigExpFloat.SinCos
public import Azurite.AzComplexBigExpFloat.ExpGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Asin
public import Azurite.AzBigExpFloat.AsinRat
public import Azurite.AzBigExpFloat.Acos
public import Azurite.AzBigExpFloat.AcosRat
public import Azurite.AzBigExpFloat.Acosh
public import Azurite.AzBigExpFloat.AcoshRat
public import Azurite.AzBigExpFloat.Atan2

@[expose] public section

/-!
# `asin z`, `acos z` and `atan z`

The principal values of DLMF §4.23(ii), with the parts of 4.23.34–4.23.38 and 4.23.36.  `asinPrecRound`, `acosPrecRound` and
`atanPrecRound` round the two parts independently, each once, with the comparisons with the exact values;
`asinGaussianRatPrecRound`, `acosGaussianRatPrecRound` and `atanGaussianRatPrecRound` do so for a Gaussian rational, which is not rounded
first.  If both parts of `z` are finite and not `0`, the parts are those of `InvTrigParts.lean`; on the real axis `asin` and `acos` use
the real functions.

**Branch cuts.**  Zeros have no signs here, so a cut goes with one side:

* the cuts of `asin` and `acos`, the real numbers with `|x| > 1`, go with the upper side (4.23.20–4.23.21 and 4.23.24–4.23.25 with
  the upper signs): `asin 2 = π/2 + i arcosh 2`, `acos 2 = −i arcosh 2`, `acos (−2) = π − i arcosh 2`;
* the cuts of `atan`, the numbers `iy` with `|y| > 1`, go with the right side (4.23.27 with the upper sign):
  `atan (±2i) = π/2 ± i artanh (1/2)`.

`atan (±i) = 0 ± ∞i`.  The values for infinities and `NaN` are those of C99 Annex G; `AzComplexFloat/InvTrig.lean` has a table.

`Equiv/InvTrig.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Floats -/

theorem invArgs_float {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    InvArgs a b [AzBigExpFloat.one] (fval a) (fval b) 1 :=
  ⟨by rw [one_mul]; exact toVal_of_isFinite ha, by rw [one_mul]; exact toVal_of_isFinite hb, ListV.single toVal_one', one_pos⟩

/-- `f`, or for `neg` its negative, rounded. -/
def signedBy (neg : Bool) (f : RoundingMode → AzBigExpFloat × Ordering) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if neg then negRounded (f (-mode)) else f mode

/-- The real part of `asin (a + bi)`. -/
def asinReRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isNormal = true ∧ b.isNormal = true then
    signedBy a.isNegative (fun m => invPartRound .asinRe a b [AzBigExpFloat.one]
      ⟨_, _, _, invArgs_float ((isNormal_iff_isFinite_ne_zero a).mp h.1).1 ((isNormal_iff_isFinite_ne_zero b).mp h.2).1,
        fval_normal_ne_zero h.1, fval_normal_ne_zero h.2⟩ p m) mode
  else if a.isZero then (.zero, .eq)
  else if a.isFinite && b.isZero then
    if le a.abs AzBigExpFloat.one then AzBigExpFloat.asinPrecRound a p mode else signedRound (!a.isNegative) piDiv2PrecRound p mode
  else AzBigExpFloat.atan2PrecRound a b.abs p mode

/-- The real part of `acos (a + bi)`. -/
def acosReRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isNormal = true ∧ b.isNormal = true then
    invPartRound .acosRe a b [AzBigExpFloat.one]
      ⟨_, _, _, invArgs_float ((isNormal_iff_isFinite_ne_zero a).mp h.1).1 ((isNormal_iff_isFinite_ne_zero b).mp h.2).1,
        fval_normal_ne_zero h.1, fval_normal_ne_zero h.2⟩ p mode
  else if a.isZero then piDiv2PrecRound p mode
  else if a.isFinite && b.isZero then
    if le a.abs AzBigExpFloat.one then AzBigExpFloat.acosPrecRound a p mode
    else if a.isNegative then piPrecRound p mode else (.zero, .eq)
  else AzBigExpFloat.atan2PrecRound b.abs a p mode

/-- The imaginary part of `asin (a + bi)`, the negative of that of `acos (a + bi)`. -/
def asinImRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isFinite = true ∧ b.isNormal = true then
    signedBy b.isNegative (fun m => invPartRound .asinIm a b [AzBigExpFloat.one]
      ⟨_, _, _, invArgs_float h.1 ((isNormal_iff_isFinite_ne_zero b).mp h.2).1, fval_normal_ne_zero h.2⟩ p m) mode
  else if a.isInfinite || b.isInfinite then (.infinity (!b.isNegative), .eq)
  else if a.isFinite && b.isZero then
    if le a.abs AzBigExpFloat.one then (.zero, .eq) else AzBigExpFloat.acoshPrecRound a.abs p mode
  else (.nan, .eq)

/-- The real part of `atan (a + bi)`. -/
def atanReRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isNormal = true ∧ b.isFinite = true then
    signedBy a.isNegative (fun m => invPartRound .atanRe a b [AzBigExpFloat.one]
      ⟨_, _, _, invArgs_float ((isNormal_iff_isFinite_ne_zero a).mp h.1).1 h.2, fval_normal_ne_zero h.1⟩ p m) mode
  else if a.isInfinite || (!a.isNaN && b.isInfinite) then signedRound (!a.isNegative) piDiv2PrecRound p mode
  else if a.isZero && b.isFinite then
    if le b.abs AzBigExpFloat.one then (.zero, .eq) else piDiv2PrecRound p mode
  else (.nan, .eq)

theorem invOk_atanIm {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true)
    (h : (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false) : InvOk .atanIm (fval a) (fval b) := by
  refine ⟨fval_normal_ne_zero hb, ?_⟩
  rw [Bool.and_eq_false_iff] at h
  rcases h with h | h
  · left
    cases a with
    | nan => simp [AzBigExpFloat.isFinite] at ha
    | infinity s => simp [AzBigExpFloat.isFinite] at ha
    | zero => simp [AzBigExpFloat.isZero] at h
    | finite s e q m hv => exact fval_normal_ne_zero rfl
  · right
    intro h1
    have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
    have h2 : |fval b| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, h1])
    unfold eqIEEE at h
    rw [partialCompare_eq, toVal_abs_of_isFinite hbf, toVal_one', h2] at h
    simp at h

/-- The imaginary part of `atan (a + bi)`. -/
def atanImRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isFinite = true ∧ b.isNormal = true ∧ (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false then
    signedBy b.isNegative (fun m => invPartRound .atanIm a b [AzBigExpFloat.one]
      ⟨_, _, _, invArgs_float h.1 ((isNormal_iff_isFinite_ne_zero b).mp h.2.1).1, invOk_atanIm h.1 h.2.1 h.2.2⟩ p m) mode
  else if a.isInfinite || b.isInfinite || b.isZero then (.zero, .eq)
  else if a.isFinite && b.isNormal then (.infinity (!b.isNegative), .eq)
  else (.nan, .eq)

/-- `asin z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asinPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinReRound z.re z.im pRe mRe) (asinImRound z.re z.im pIm mIm)

/-- `acos z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acosPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (acosReRound z.re z.im pRe mRe) (negRounded (asinImRound z.re z.im pIm (-mIm)))

/-- `atan z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def atanPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (atanReRound z.re z.im pRe mRe) (atanImRound z.re z.im pIm mIm)

/-! ### Gaussian rationals -/

/-- The numerators and the denominator of a Gaussian rational as floats. -/
theorem invArgs_rat (w : AzGaussianRat) :
    InvArgs (.ofAzInt w.num.re) (.ofAzInt w.num.im) [.ofAzNat w.den] w.toComplex.re w.toComplex.im w.den.toNat := by
  have hd := den_pos w
  refine ⟨?_, ?_, ListV.single (toVal_ofAzNat _), hd⟩
  · rw [toVal_ofAzInt, toComplex_re_eq, mul_div_cancel₀ _ hd.ne']
  · rw [toVal_ofAzInt, toComplex_im_eq, mul_div_cancel₀ _ hd.ne']

theorem re_ne_zero_of_num {w : AzGaussianRat} (h : w.re.num ≠ 0) : w.toComplex.re ≠ 0 := by
  show ((AzRat.toRat w.re : ℚ) : ℝ) ≠ 0
  exact_mod_cast toRat_ne_zero h

theorem im_ne_zero_of_num {w : AzGaussianRat} (h : w.im.num ≠ 0) : w.toComplex.im ≠ 0 := by
  show ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0
  exact_mod_cast toRat_ne_zero h

/-- `invVal k w`, for a Gaussian rational. -/
def invRatRound (k : InvKind) (w : AzGaussianRat) (h : InvOk k w.toComplex.re w.toComplex.im) (p : Nat) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  invPartRound k (.ofAzInt w.num.re) (.ofAzInt w.num.im) [.ofAzNat w.den] ⟨_, _, _, invArgs_rat w, h⟩ p mode

/-- The real part of `asin w`. -/
def asinRatReRound (w : AzGaussianRat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if ha : w.re.num = 0 then (.zero, .eq)
  else if hb : w.im.num = 0 then
    if w.re.num ≤ w.re.den then asinRatPrecRound w.re p mode else signedRound w.re.sign piDiv2PrecRound p mode
  else signedBy (!w.re.sign) (invRatRound .asinRe w ⟨re_ne_zero_of_num ha, im_ne_zero_of_num hb⟩ p) mode

/-- The real part of `acos w`. -/
def acosRatReRound (w : AzGaussianRat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if ha : w.re.num = 0 then piDiv2PrecRound p mode
  else if hb : w.im.num = 0 then
    if w.re.num ≤ w.re.den then acosRatPrecRound w.re p mode else if w.re.sign then (.zero, .eq) else piPrecRound p mode
  else invRatRound .acosRe w ⟨re_ne_zero_of_num ha, im_ne_zero_of_num hb⟩ p mode

/-- The imaginary part of `asin w`. -/
def asinRatImRound (w : AzGaussianRat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hb : w.im.num = 0 then
    if w.re.num ≤ w.re.den then (.zero, .eq) else acoshRatPrecRound w.re.abs p mode
  else signedBy (!w.im.sign) (invRatRound .asinIm w (im_ne_zero_of_num hb) p) mode

/-- The real part of `atan w`. -/
def atanRatReRound (w : AzGaussianRat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if ha : w.re.num = 0 then
    if w.im.num ≤ w.im.den then (.zero, .eq) else piDiv2PrecRound p mode
  else signedBy (!w.re.sign) (invRatRound .atanRe w (re_ne_zero_of_num ha) p) mode

theorem invOk_atanRatIm {w : AzGaussianRat} (hb : w.im.num ≠ 0) (h : ¬ (w.re.num = 0 ∧ w.im.num = w.im.den)) :
    InvOk .atanIm w.toComplex.re w.toComplex.im := by
  refine ⟨im_ne_zero_of_num hb, ?_⟩
  by_cases ha : w.re.num = 0
  · right
    intro h1
    refine h ⟨ha, (abs_toRat_eq_one_iff w.im).mp ?_⟩
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs]; exact h1)
  · exact Or.inl (re_ne_zero_of_num ha)

/-- The imaginary part of `atan w`. -/
def atanRatImRound (w : AzGaussianRat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hb : w.im.num = 0 then (.zero, .eq)
  else if h : w.re.num = 0 ∧ w.im.num = w.im.den then (.infinity w.im.sign, .eq)
  else signedBy (!w.im.sign) (invRatRound .atanIm w (invOk_atanRatIm hb h) p) mode

/-- `asin w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asinGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinRatReRound w pRe mRe) (asinRatImRound w pIm mIm)

/-- `acos w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acosGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (acosRatReRound w pRe mRe) (negRounded (asinRatImRound w pIm (-mIm)))

/-- `atan w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def atanGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (atanRatReRound w pRe mRe) (atanRatImRound w pIm mIm)

end Azurite.AzComplexBigExpFloat
