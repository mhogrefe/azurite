/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.InvHyp
public import Azurite.AzBigExpFloat.Acsc
public import Azurite.AzBigExpFloat.Asec
public import Azurite.AzBigExpFloat.Asech
public import Azurite.Theory.Transcendental.InverseRecip

@[expose] public section

/-!
# `acsc z`, `asec z`, `acot z`, `acsch z`, `asech z` and `acoth z`

The principal values of DLMF 4.23.7–4.23.9 and 4.37.7–4.37.9: `acsc z = asin (1/z)`, `asec z = acos (1/z)`, `acot z = atan (1/z)`,
`acsch z = asinh (1/z)`, `asech z = acosh (1/z)` and `acoth z = atanh (1/z)`.  The two parts are rounded independently, each once, with the
comparisons with the exact values, also for a Gaussian rational (`…GaussianRatPrecRound`), which is not rounded first.

**`1/z` is not rounded.**  It is the conjugate of `z/|z|² = a/N + (b/N) i` for `z = a + bi` and `N = a² + b²`.  The functions of
`InvTrigParts.lean` take such quotients, and `N` as a list of exact terms, so it is never formed, however different the exponents of `a`
and `b` are.  The parts at `z/|z|²` are `recipAsinReRound` and so on; on the real axis they are real functions of `a`.

**Branch cuts.**  Zeros have no signs here.  The cuts on the real axis go with the upper side, and those on the imaginary axis with the
right side of `z`, as for the other functions: `asec (1/2) = i arcosh 2`, `acsc (1/2) = π/2 − i arcosh 2`,
`acot (i/2) = π/2 − i artanh (1/2)`, `acoth (1/2) = artanh (1/2) − (π/2) i`.

**Other values.**

* If a part of `z` is infinite, `1/z` is `0`, also if the other part is `NaN`.
* At `z = 0` the values are those next to `0` on the positive real axis, on the upper side of a cut, as `arg 0 = 0` for `ln 0`:
  `acsc 0 = π/2 − ∞i`, `asec 0 = ∞i`, `asech 0 = ∞`, `acot 0 = π/2`, `acoth 0 = −(π/2) i`.  Only `acsch 0` is `NaN` in both parts, as for the
  real function `AzBigExpFloat.acsch`: the sign of the infinity is not known.  With signed zeros it is (`AzComplexFloat/InvRecip.lean`).
* `acot (±i) = 0 ∓ ∞i` and `acoth (±1) = ±∞`.
* For a `NaN` next to a finite part `1/z` is `NaN` in both parts, but a zero part stays `0`.

`Equiv/InvRecip.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The parts at `z/|z|²` -/

/-- Terms with the sum `|a + bi|²`. -/
def normTerms (a b : AzBigExpFloat) : List AzBigExpFloat := [exactMul a a, exactMul b b]

theorem invArgs_recip {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isFinite = true) (h0 : fval a ≠ 0 ∨ fval b ≠ 0) :
    InvArgs a b (normTerms a b) (recipC ⟨fval a, fval b⟩).re (recipC ⟨fval a, fval b⟩).im (fval a ^ 2 + fval b ^ 2) := by
  have hN : 0 < fval a ^ 2 + fval b ^ 2 := by
    rcases h0 with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  have h1 := toVal_of_isFinite ha
  have h2 := toVal_of_isFinite hb
  refine ⟨?_, ?_, ?_, hN⟩
  · rw [recipC_re, h1]; dsimp only; rw [mul_div_cancel₀ _ hN.ne']
  · rw [recipC_im, h2]; dsimp only; rw [mul_div_cancel₀ _ hN.ne']
  · exact (ListV.cons (toVal_exactMul_coe h1 h1) (ListV.single (toVal_exactMul_coe h2 h2))).congr (by ring)

theorem recip_re_ne_zero {x : ℝ} (hx : x ≠ 0) (y : ℝ) : (recipC ⟨x, y⟩).re ≠ 0 := by
  rw [recipC_re]
  have : 0 < x ^ 2 := by positivity
  exact div_ne_zero hx (by dsimp only; positivity)

theorem recip_im_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) : (recipC ⟨x, y⟩).im ≠ 0 := by
  rw [recipC_im]
  have : 0 < y ^ 2 := by positivity
  exact div_ne_zero hy (by dsimp only; positivity)

theorem finite_of_normal {a : AzBigExpFloat} (h : a.isNormal = true) : a.isFinite = true :=
  ((isNormal_iff_isFinite_ne_zero a).mp h).1

/-- The real part of `asin (z/|z|²)`, that of `acsc z`. -/
def recipAsinReRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isNormal = true ∧ b.isNormal = true then
    signedBy a.isNegative (fun m => invPartRound .asinRe a b (normTerms a b)
      ⟨_, _, _, invArgs_recip (finite_of_normal h.1) (finite_of_normal h.2) (Or.inl (fval_normal_ne_zero h.1)),
        recip_re_ne_zero (fval_normal_ne_zero h.1) _, recip_im_ne_zero _ (fval_normal_ne_zero h.2)⟩ p m) mode
  else if a.isInfinite || b.isInfinite || (a.isZero && !b.isZero) then (.zero, .eq)
  else if a.isNormal && b.isZero then
    if le AzBigExpFloat.one a.abs then acscPrecRound a p mode else signedRound (!a.isNegative) piDiv2PrecRound p mode
  else (.nan, .eq)

/-- The real part of `acos (z/|z|²)`, that of `asec z`. -/
def recipAcosReRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isNormal = true ∧ b.isNormal = true then
    invPartRound .acosRe a b (normTerms a b)
      ⟨_, _, _, invArgs_recip (finite_of_normal h.1) (finite_of_normal h.2) (Or.inl (fval_normal_ne_zero h.1)),
        recip_re_ne_zero (fval_normal_ne_zero h.1) _, recip_im_ne_zero _ (fval_normal_ne_zero h.2)⟩ p mode
  else if a.isInfinite || b.isInfinite || (a.isZero && !b.isZero) then piDiv2PrecRound p mode
  else if a.isNormal && b.isZero then
    if le AzBigExpFloat.one a.abs then asecPrecRound a p mode else if a.isNegative then piPrecRound p mode else (.zero, .eq)
  else (.nan, .eq)

/-- The imaginary part of `asin (z/|z|²)`, that of `asec z` and the negative of that of `acsc z`. -/
def recipAsinImRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isFinite = true ∧ b.isNormal = true then
    signedBy b.isNegative (fun m => invPartRound .asinIm a b (normTerms a b)
      ⟨_, _, _, invArgs_recip h.1 (finite_of_normal h.2) (Or.inr (fval_normal_ne_zero h.2)),
        recip_im_ne_zero _ (fval_normal_ne_zero h.2)⟩ p m) mode
  else if a.isInfinite || b.isInfinite then (.zero, .eq)
  else if a.isZero && b.isZero then (.infinity true, .eq)
  else if a.isNormal && b.isZero then
    if le AzBigExpFloat.one a.abs then (.zero, .eq) else asechPrecRound a.abs p mode
  else (.nan, .eq)

/-- The real part of `atan (z/|z|²)`, that of `acot z`. -/
def recipAtanReRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isNormal = true ∧ b.isFinite = true then
    signedBy a.isNegative (fun m => invPartRound .atanRe a b (normTerms a b)
      ⟨_, _, _, invArgs_recip (finite_of_normal h.1) h.2 (Or.inl (fval_normal_ne_zero h.1)),
        recip_re_ne_zero (fval_normal_ne_zero h.1) _⟩ p m) mode
  else if a.isInfinite || b.isInfinite then (.zero, .eq)
  else if a.isZero && b.isFinite then
    if le AzBigExpFloat.one b.abs then (.zero, .eq) else piDiv2PrecRound p mode
  else (.nan, .eq)

theorem abs_one_of_eqIEEE {b : AzBigExpFloat} (hb : b.isFinite = true) : eqIEEE b.abs AzBigExpFloat.one = true ↔ |fval b| = 1 := by
  unfold eqIEEE
  rw [partialCompare_eq, toVal_abs_of_isFinite hb, toVal_one']
  simp

theorem invOk_recipAtanIm {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true)
    (h : (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false) :
    InvOk .atanIm (recipC ⟨fval a, fval b⟩).re (recipC ⟨fval a, fval b⟩).im := by
  have hb0 := fval_normal_ne_zero hb
  refine ⟨recip_im_ne_zero _ hb0, ?_⟩
  by_cases ha0 : fval a = 0
  · right
    intro h1
    have hz : a.isZero = true := by
      by_contra hc
      exact fval_normal_ne_zero ((isNormal_iff_isFinite_ne_zero a).mpr ⟨ha, fun h' => hc (by rw [h']; rfl)⟩) ha0
    rw [hz, Bool.true_and] at h
    refine absurd ((abs_one_of_eqIEEE (finite_of_normal hb)).mpr ?_) (by rw [h]; simp)
    rw [recipC_im, ha0] at h1
    dsimp only at h1
    have h2 : fval b ^ 2 = 1 := by
      have h3 : fval b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      field_simp at h1
      refine mul_left_cancel₀ h3 ?_
      linear_combination -h1
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp (by rw [sq_abs, h2])
  · exact Or.inl (recip_re_ne_zero ha0 _)

/-- The imaginary part of `atan (z/|z|²)`, the negative of that of `acot z`. -/
def recipAtanImRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.isFinite = true ∧ b.isNormal = true ∧ (a.isZero && eqIEEE b.abs AzBigExpFloat.one) = false then
    signedBy b.isNegative (fun m => invPartRound .atanIm a b (normTerms a b)
      ⟨_, _, _, invArgs_recip h.1 (finite_of_normal h.2.1) (Or.inr (fval_normal_ne_zero h.2.1)),
        invOk_recipAtanIm h.1 h.2.1 h.2.2⟩ p m) mode
  else if a.isInfinite || b.isInfinite || b.isZero then (.zero, .eq)
  else if a.isFinite && b.isNormal then (.infinity (!b.isNegative), .eq)
  else (.nan, .eq)

/-- The imaginary part of `asech (a + bi)`. -/
def asechImRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  signedBy (!b.isNegative) (recipAcosReRound a b p) mode

/-! ### The functions -/

/-- `acsc z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acscPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.isZero then pair (piDiv2PrecRound pRe mRe) (.infinity false, .eq)
    else
      pair (recipAsinReRound z.re z.im pRe mRe)
        (negRounded (recipAsinImRound z.re z.im pIm (-mIm)))

/-- `asec z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asecPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.isZero then pair (.zero, .eq) (.infinity true, .eq)
    else
      pair (recipAcosReRound z.re z.im pRe mRe)
        (recipAsinImRound z.re z.im pIm mIm)

/-- `acot z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acotPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipAtanReRound z.re z.im pRe mRe)
      (negRounded (recipAtanImRound z.re z.im pIm (-mIm)))

/-- `acsch z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acschPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.isZero then (nan, .eq, .eq)
    else
      pair (recipAsinImRound z.im z.re pRe mRe)
        (negRounded (recipAsinReRound z.im z.re pIm (-mIm)))

/-- `asech z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asechPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.isZero then pair (.infinity true, .eq) (.zero, .eq)
    else
      pair (recipAsinImRound z.re z.im.abs pRe mRe)
        (asechImRound z.re z.im pIm mIm)

/-- `acoth z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acothPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipAtanImRound z.im z.re pRe mRe)
      (negRounded (recipAtanReRound z.im z.re pIm (-mIm)))

/-! ### Gaussian rationals -/

/-- `w/|w|²`. -/
def recipRat (w : AzGaussianRat) : AzGaussianRat := (w⁻¹).conj

/-- The conjugate of a rounded result. -/
def conjRound (r : Rounded) : Rounded := (r.1.conj, r.2.1, r.2.2.swap)

/-- `acsc w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acscGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then pair (piDiv2PrecRound pRe mRe) (.infinity false, .eq)
  else conjRound (asinGaussianRatPrecRound (recipRat w) pRe pIm mRe (-mIm))

/-- `asec w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asecGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then pair (.zero, .eq) (.infinity true, .eq)
  else conjRound (acosGaussianRatPrecRound (recipRat w) pRe pIm mRe (-mIm))

/-- `acot w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acotGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then pair (piDiv2PrecRound pRe mRe) (.zero, .eq)
  else conjRound (atanGaussianRatPrecRound (recipRat w) pRe pIm mRe (-mIm))

/-- `acsch w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acschGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then (nan, .eq, .eq)
  else conjRound (asinhGaussianRatPrecRound (recipRat w) pRe pIm mRe (-mIm))

/-- `asech w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asechGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then pair (.infinity true, .eq) (.zero, .eq)
  else conjRound (acoshGaussianRatPrecRound (recipRat w) pRe pIm mRe (-mIm))

/-- `acoth w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acothGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then pair (.zero, .eq) (negRounded (piDiv2PrecRound pIm (-mIm)))
  else conjRound (atanhGaussianRatPrecRound (recipRat w) pRe pIm mRe (-mIm))

end Azurite.AzComplexBigExpFloat
