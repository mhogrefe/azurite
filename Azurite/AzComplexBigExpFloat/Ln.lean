/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnParts
public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzBigExpFloat.Atan2
public import Azurite.AzBigExpFloat.Atan2Rat
public import Azurite.AzBigExpFloat.LnRat
public import Azurite.AzGaussianRat.Arith
public import Azurite.AzGaussianRat.Parts
public import Azurite.AzGaussianRat.Unary

@[expose] public section

/-!
# `ln z` and `ln(1 + z)`

The principal logarithms, with imaginary parts in `(−π, π]`, each part rounded once, independently:

* `lnPrecRound z`: `ln |z|` (`lnAbsPrecRound`) and the argument of `z` (`atan2PrecRound`);
* `lnP1PrecRound z`: `ln |1 + z|` and the argument of `1 + z` (`argOnePlusPrecRound`); `1 + z` is not
  rounded first;
* `lnGaussianRatPrecRound w`, `lnP1GaussianRatPrecRound w`: the same for a Gaussian rational, from the
  exact rational `|w|²`.

Special values (Malachite's, those of `clog` in Annex G of the C99 standard without the signs of zeros):
the real part is `+∞` if a part of the argument is infinite, even if the other one is `NaN`, and `−∞` for
`ln 0`; the imaginary part is `atan2`, which is `NaN` if a part is; the negative axis goes with the upper
side.
-/

namespace Azurite.AzComplexBigExpFloat

/-- `ln |z|`, or `ln |1 + z|` (`plus`), rounded to precision `p ≠ 0` with `mode`. -/
def lnAbsPrecRound (plus : Bool) (z : AzComplexBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if z.isInfinite then (.infinity true, .eq)
  else if h : z.re.isFinite = true ∧ z.im.isFinite = true then
    AzBigExpFloat.lnAbsPrecRound plus z.re z.im h.1 h.2 p mode
  else (.nan, .eq)

/-- `ln z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def lnPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    pair (lnAbsPrecRound false z pRe mRe) (AzBigExpFloat.atan2PrecRound z.im z.re pIm mIm)

/-- A float with the sign of `1 + a`: `±1` or `0`. -/
def signOnePlus (a : AzBigExpFloat) : AzBigExpFloat :=
  if AzBigExpFloat.lt a (-.one) then -.one else if AzBigExpFloat.lt (-.one) a then .one else .zero

/-- The argument of `1 + z`, rounded to precision `p ≠ 0` with `mode`. -/
def argOnePlusPrecRound (z : AzComplexBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if h : z.re.isFinite = true ∧ z.im.isNormal = true
      ∧ AzBigExpFloat.partialCompare z.re (-.one) ≠ some .eq then
    AzBigExpFloat.argOnePlusPrecRound z.re z.im h.1 h.2.1
      (fun h1 => h.2.2 (by
        rw [AzBigExpFloat.partialCompare_eq, AzBigExpFloat.toVal_of_isFinite h.1,
          AzBigExpFloat.toVal_neg_of_coe AzBigExpFloat.toVal_one', Option.some.injEq]
        exact compare_eq_iff_eq.mpr (by exact_mod_cast (by linarith : AzBigExpFloat.fval z.re = -1))))
      p mode
  else if z.isFinite then AzBigExpFloat.atan2PrecRound z.im (signOnePlus z.re) p mode
  else AzBigExpFloat.atan2PrecRound z.im z.re p mode

/-- `ln(1 + z)`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def lnP1PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (lnAbsPrecRound true z pRe mRe) (argOnePlusPrecRound z pIm mIm)

/-! ### Gaussian rationals -/

/-- `ln w` for a Gaussian rational `w`, the parts rounded independently; the real part is half the
logarithm of the exact rational `|w|²`, and `−∞` for `w = 0`. -/
def lnGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    let r := AzBigExpFloat.lnRatPrecRound w.absSquared pRe mRe
    pair (r.1 <<< AzInt.ofInt (-1), r.2) (AzBigExpFloat.atan2RatPrecRound w.im w.re pIm mIm)

/-- `ln(1 + w)` for a Gaussian rational `w`: `1 + w` is exact. -/
def lnP1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnGaussianRatPrecRound (1 + w) pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
