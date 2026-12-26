/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ExpParts
public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzBigExpFloat.ExpRat
public import Azurite.AzBigExpFloat.ExpM1Rat
public import Azurite.AzBigExpFloat.Equiv.CosRatBracket
public import Azurite.AzBigExpFloat.Equiv.SinRatBracket
public import Azurite.AzGaussianRat.Parts

@[expose] public section

/-!
# `e^w` and `e^w − 1` for a Gaussian rational `w`

`expGaussianRatPrecRound w pRe pIm mRe mIm` and `expM1GaussianRatPrecRound w pRe pIm mRe mIm` round
each part once; `w` is not rounded first.  For `w = a + ib` with `b ≠ 0` the parts are certified Ziv
loops without fuel, as for floats (`ExpParts.lean`):

* `expReRatPrecRound`, `expImRatPrecRound`: `e^a cos b`, `e^a sin b`, from the products of the
  brackets of `e^a` and of `cos b` or `sin b` at the rationals;
* `expM1ReRatPrecRound`: `e^a cos b − 1`, the same with `−1` added in the rounding, `a` replaced by
  `−(p + 70)` below that.

A tiny `w` needs no series here: a working precision of a few times the number of bits of `w` is
enough, even for the cancellation near `a = b²/2`.

`Equiv/ExpGaussianRat.lean` proves the results correctly rounded.
-/

namespace Azurite.AzBigExpFloat

/-! ### Enclosures -/

/-- The enclosure of `sin q`. -/
def sinRatEncl (q : AzRat) (w : ℕ) : Encl :=
  if q.sign then sinRatBracket q w else (-(sinRatBracket q w).2, -(sinRatBracket q w).1)

theorem expRatEncl_eCv (q : AzRat) : ECv (expRatBracket q) (Real.exp (AzRat.toRat q : ℝ)) :=
  ⟨expRatEps (AzRat.toRat q : ℝ), tendsto_expRatEps _, fun _ hw => expRatBracket_spec hw q⟩

theorem cosRatEncl_eCv (q : AzRat) : ECv (cosRatBracket q) (Real.cos (AzRat.toRat q : ℝ)) :=
  ⟨cosRatEps q, tendsto_cosRatEps q, fun _ hw => cosRatBracket_spec q hw⟩

theorem sinRatEncl_eCv {q : AzRat} (h0 : q.num ≠ 0) :
    ECv (sinRatEncl q) (Real.sin (AzRat.toRat q : ℝ)) := by
  refine ⟨sinRatEps q, tendsto_sinRatEps q, fun w hw => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := sinRatBracket_spec q hw
  rw [sin_toRat_eq q h0]
  unfold sinRatEncl
  split_ifs with hs
  · rw [one_mul]
    exact ⟨lo, hi, hlo, hhi, h1, h2, h3⟩
  · exact ⟨-hi, -lo, toVal_neg_of_coe hhi, toVal_neg_of_coe hlo, by linarith, by linarith,
      by linarith⟩

theorem toRat_ne_zero {q : AzRat} (h0 : q.num ≠ 0) : AzRat.toRat q ≠ 0 := fun h =>
  h0 ((AzRat.toRat_eq_zero_iff q).mp (by rw [h, Rat.cast_zero]))

theorem toVal_zero_coe : zero.toVal = some ((0 : ℝ) : EReal) := by rw [toVal_zero, EReal.coe_zero]

theorem irrational_exp_mul_cos_toRat (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) :
    Irrational (0 + Real.exp (AzRat.toRat a : ℝ) * Real.cos (AzRat.toRat b : ℝ)) := by
  rw [zero_add]; exact irrational_exp_mul_cos_rat _ (toRat_ne_zero hb)

theorem irrational_exp_mul_sin_toRat (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) :
    Irrational (0 + Real.exp (AzRat.toRat a : ℝ) * Real.sin (AzRat.toRat b : ℝ)) := by
  rw [zero_add]; exact irrational_exp_mul_sin_rat _ (toRat_ne_zero hb)

theorem irrational_exp_mul_cos_sub_one_toRat (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) :
    Irrational (-1 + Real.exp (AzRat.toRat a : ℝ) * Real.cos (AzRat.toRat b : ℝ)) := by
  have h := (irrational_exp_mul_cos_rat (AzRat.toRat a) (toRat_ne_zero hb)).intCast_add (-1)
  rwa [Int.cast_neg, Int.cast_one] at h

/-! ### The parts -/

/-- `e^a cos b` for rationals `a` and `b ≠ 0`, rounded to precision `p` with `mode`, with the
comparison against the exact value. -/
def expReRatPrecRound (a b : AzRat) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox zero (prodEncl (expRatBracket a) (cosRatBracket b))) p mode
    (p + zivGuardBits)
    (shiftApprox_isSome_exists toVal_zero_coe
      ((expRatEncl_eCv a).prod (Real.exp_pos _).le (cosRatEncl_eCv b))
      (irrational_exp_mul_cos_toRat a hb) p mode _ (by unfold zivGuardBits; omega))

/-- `e^a sin b` for rationals `a` and `b ≠ 0`, rounded to precision `p` with `mode`, with the
comparison against the exact value. -/
def expImRatPrecRound (a b : AzRat) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoopCertified (shiftApprox zero (prodEncl (expRatBracket a) (sinRatEncl b))) p mode
    (p + zivGuardBits)
    (shiftApprox_isSome_exists toVal_zero_coe
      ((expRatEncl_eCv a).prod (Real.exp_pos _).le (sinRatEncl_eCv hb))
      (irrational_exp_mul_sin_toRat a hb) p mode _ (by unfold zivGuardBits; omega))

/-- `max(a, −(p + 70))`: below this bound `e^a cos b − 1` rounds as at the bound. -/
def expM1ReRatClamp (a : AzRat) (p : ℕ) : AzRat :=
  let c := (AzInt.ofInt (-((p : ℤ) + 70))).toAzRat
  if a < c then c else a

/-- `e^a cos b − 1` for rationals `a` and `b ≠ 0`, rounded to precision `p` with `mode`, with the
comparison against the exact value. -/
def expM1ReRatPrecRound (a b : AzRat) (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoopCertified
    (shiftApprox (-one) (prodEncl (expRatBracket (expM1ReRatClamp a p)) (cosRatBracket b))) p mode
    (p + zivGuardBits)
    (shiftApprox_isSome_exists (toVal_neg_of_coe toVal_one')
      ((expRatEncl_eCv _).prod (Real.exp_pos _).le (cosRatEncl_eCv b))
      (irrational_exp_mul_cos_sub_one_toRat _ hb) p mode _ (by unfold zivGuardBits; omega))

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

/-- `e^w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def expGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hb : w.im.num = 0 then pair (AzBigExpFloat.expRatPrecRound w.re pRe mRe) (.zero, .eq)
    else pair (AzBigExpFloat.expReRatPrecRound w.re w.im hb pRe mRe)
      (AzBigExpFloat.expImRatPrecRound w.re w.im hb pIm mIm)

/-- `e^w − 1`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def expM1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hb : w.im.num = 0 then pair (AzBigExpFloat.expM1RatPrecRound w.re pRe mRe) (.zero, .eq)
    else pair (AzBigExpFloat.expM1ReRatPrecRound w.re w.im hb pRe mRe)
      (AzBigExpFloat.expImRatPrecRound w.re w.im hb pIm mIm)

end Azurite.AzComplexBigExpFloat
