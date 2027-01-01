/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.RecipTrig
public import Azurite.AzComplexBigExpFloat.InvTrig

@[expose] public section

/-!
# `asin z`, `acos z` and `atan z` on `AzComplexFloat`

The principal values of DLMF §4.23(ii).  The parts are those of `AzComplexBigExpFloat/InvTrig.lean`, each rounded once and fitted into
the exponent range.

**Branch cuts.**  The sign of a zero chooses the side: that of `b` for `asin` and `acos` on the real axis with `|a| > 1`, that of `a`
for `atan` on the imaginary axis with `|b| > 1`.  So `asin (2 + 0i) = π/2 + i arcosh 2` and `asin (2 − 0i) = π/2 − i arcosh 2`, and
`atan (+0 + 2i) = π/2 + i artanh (1/2)`, `atan (−0 + 2i) = −π/2 + i artanh (1/2)`.

**Special values** for `z = a + bi`, those of `casin`, `cacos` and `catan` in C99 (Annex G).  `s` and `t` are the signs of `a` and `b`, also
for zeros:

| `a` | `b` | `asin z` | `acos z` | `atan z` |
|---|---|---|---|---|
| `±0` | finite | `s0`, … | `π/2`, … | `s0` for `b² ≤ 1` and `sπ/2` for `b² > 1`, … |
| finite | `±0` | …, `t0` for `a² ≤ 1` | …, `−t0` for `a² ≤ 1`; `+0`, … for `a ≥ 1` | …, `t0` |
| `±0` | `±1` | `s0`, … | `π/2`, … | `s0 + t∞ i` |
| `±∞` | finite | `sπ/2 + t∞ i` | `0` or `π`, `−t∞` | `sπ/2 + t0 i` |
| finite | `±∞` | `s0 + t∞ i` | `π/2 − t∞ i` | `sπ/2 + t0 i` |
| `±∞` | `±∞` | `sπ/4 + t∞ i` | `π/4` or `3π/4`, `−t∞` | `sπ/2 + t0 i` |
| `±∞` | `NaN` | `NaN + ∞i` | `NaN − ∞i` | `sπ/2 + 0i` |
| `NaN` | `±∞` | `NaN + t∞ i` | `NaN − t∞ i` | `NaN + t0 i` |
| `±0` | `NaN` | `s0 + NaN i` | `π/2 + NaN i` | `NaN + NaN i` |
| `NaN` | `±0` | `NaN + NaN i` | `NaN + NaN i` | `NaN + t0 i` |

and `NaN + NaN i` for any other `z` with a `NaN` part.  Where C99 leaves a sign open (a `NaN` imaginary part next to an infinite
real part), `NaN` counts as positive.

`asinGaussianRatPrecRound`, `acosGaussianRatPrecRound` and `atanGaussianRatPrecRound` are the same for a Gaussian rational; the zero
parts of a rational count as `+0`, and exact zeros in the results are `+0`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (asinReRound acosReRound asinImRound atanReRound atanImRound signedBy)

/-- The imaginary part of `asin (a + ib)`, or for `neg` its negative, that of `acos (a + ib)`, fitted. -/
def asinImFit (neg : Bool) (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (signedBy (neg != b.isNegZero) (asinImRound a.big b.big p) mode) p mode (neg != b.signBit)

/-- The real part of `atan (a + ib)`, fitted. -/
def atanReFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (signedBy a.isNegZero (atanReRound a.big b.big p) mode) p mode a.signBit

/-- `asin z`, each part rounded once (`NaN` for a zero precision). -/
def asinPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (asinReRound z.re.big z.im.big pRe mRe) pRe mRe z.re.signBit) (asinImFit false z.re z.im pIm mIm)

/-- `acos z`, each part rounded once (`NaN` for a zero precision). -/
def acosPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (acosReRound z.re.big z.im.big pRe mRe) pRe mRe true) (asinImFit true z.re z.im pIm mIm)

/-- `atan z`, each part rounded once (`NaN` for a zero precision). -/
def atanPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (atanReFit z.re z.im pRe mRe) (AzFloat.fitRange (atanImRound z.re.big z.im.big pIm mIm) pIm mIm z.im.signBit)

/-- `asin z` at the larger precision of the parts, to nearest. -/
def asin (z : AzComplexFloat) : AzComplexFloat :=
  (asinPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `acos z` at the larger precision of the parts, to nearest. -/
def acos (z : AzComplexFloat) : AzComplexFloat :=
  (acosPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `atan z` at the larger precision of the parts, to nearest. -/
def atan (z : AzComplexFloat) : AzComplexFloat :=
  (atanPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-! ### Gaussian rationals -/

/-- `asin w`, each part rounded once. -/
def asinGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.asinGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `acos w`, each part rounded once. -/
def acosGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.acosGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `atan w`, each part rounded once. -/
def atanGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.atanGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
