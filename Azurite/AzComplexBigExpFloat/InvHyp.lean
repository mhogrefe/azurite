/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.InvTrig
public import Azurite.Theory.Transcendental.InverseHyp

@[expose] public section

/-!
# `asinh z`, `acosh z` and `atanh z`

The principal values of DLMF §4.37(ii).  `asinhPrecRound`, `acoshPrecRound` and `atanhPrecRound` round the two parts independently, each
once, with the comparisons with the exact values; `asinhGaussianRatPrecRound`, `acoshGaussianRatPrecRound` and
`atanhGaussianRatPrecRound` do so for a Gaussian rational, which is not rounded first.  All parts are those of `InvTrig.lean`: for
`z = a + bi`

* `asinh z` and `atanh z` are `asin (b + ai)` and `atan (b + ai)` with the parts exchanged;
* `acosh z` is `i acos z`, or `−i acos z` for `b < 0`, so its real part is not negative.

**Branch cuts.**  Zeros have no signs here, so a cut goes with one side:

* the cuts of `asinh`, the numbers `iy` with `|y| > 1`, go with the right side (4.37.17–4.37.18 with the upper signs):
  `asinh (±2i) = arcosh 2 ± (π/2) i`;
* the cut of `acosh`, the real numbers `x < 1`, goes with the upper side (4.37.22–4.37.23): `acosh (1/2) = (π/3) i`,
  `acosh (−2) = arcosh 2 + π i`;
* the cuts of `atanh`, the real numbers with `|x| > 1`, go with the upper side (4.37.25): `atanh (±2) = ± artanh (1/2) + (π/2) i`.

`atanh (±1) = ±∞ + 0i`.  The values for infinities and `NaN` are those of C99 Annex G; `AzComplexFloat/InvHyp.lean` has a table.

`Equiv/InvHyp.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

/-- The imaginary part of `acosh (a + bi)`. -/
def acoshImRound (a b : AzBigExpFloat) (p : Nat) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  signedBy b.isNegative (acosReRound a b p) mode

/-- `asinh z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asinhPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinImRound z.im z.re pRe mRe)
      (asinReRound z.im z.re pIm mIm)

/-- `acosh z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acoshPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinImRound z.re z.im.abs pRe mRe)
      (acoshImRound z.re z.im pIm mIm)

/-- `atanh z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def atanhPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (atanImRound z.im z.re pRe mRe)
      (atanReRound z.im z.re pIm mIm)

/-! ### Gaussian rationals -/

/-- The Gaussian rational with the parts exchanged. -/
def swapRat (w : AzGaussianRat) : AzGaussianRat := .ofParts w.im w.re

/-- `asinh w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def asinhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinRatImRound (swapRat w) pRe mRe)
      (asinRatReRound (swapRat w) pIm mIm)

/-- `acosh w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def acoshGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinRatImRound (.ofParts w.re w.im.abs) pRe mRe)
      (signedBy (!w.im.sign) (acosRatReRound w pIm) mIm)

/-- `atanh w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def atanhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (atanRatImRound (swapRat w) pRe mRe)
      (atanRatReRound (swapRat w) pIm mIm)

end Azurite.AzComplexBigExpFloat
