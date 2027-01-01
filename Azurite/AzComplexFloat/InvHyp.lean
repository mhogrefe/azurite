/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvTrig
public import Azurite.AzComplexBigExpFloat.InvHyp

@[expose] public section

/-!
# `asinh z`, `acosh z` and `atanh z` on `AzComplexFloat`

The principal values of DLMF §4.37(ii).  The parts are those of `AzComplexBigExpFloat/InvHyp.lean`, each rounded once and fitted into
the exponent range.

**Branch cuts.**  The sign of a zero chooses the side: that of `a` for `asinh` on the imaginary axis with `|b| > 1`, that of `b` for
`acosh` on the real axis with `a < 1` and for `atanh` with `|a| > 1`.  So `asinh (±0 + 2i) = ± arcosh 2 + (π/2) i`,
`acosh (−2 ± 0i) = arcosh 2 ± π i` and `atanh (2 ± 0i) = artanh (1/2) ± (π/2) i`.

**Special values** for `z = a + bi`, those of `casinh`, `cacosh` and `catanh` in C99 (Annex G).  `s` and `t` are the signs of `a` and `b`,
also for zeros:

| `a` | `b` | `asinh z` | `acosh z` | `atanh z` |
|---|---|---|---|---|
| `±0` | finite | `s0`, … for `b² ≤ 1` | …, `tπ/2` | `s0`, … |
| finite | `±0` | …, `t0` | `+0`, … for `a² ≤ 1`; …, `t0` for `a ≥ 1` | …, `t0` for `a² ≤ 1`; …, `tπ/2` for `a² > 1` |
| `±1` | `±0` | …, `t0` | `+0`, `t0` or `tπ` | `s∞ + t0 i` |
| `±∞` | finite | `s∞ + t0 i` | `+∞`, `t0` or `tπ` | `s0 + tπ/2 i` |
| finite | `±∞` | `s∞ + tπ/2 i` | `+∞ + tπ/2 i` | `s0 + tπ/2 i` |
| `±∞` | `±∞` | `s∞ + tπ/4 i` | `+∞`, `tπ/4` or `3tπ/4` | `s0 + tπ/2 i` |
| `±∞` | `NaN` | `s∞ + NaN i` | `+∞ + NaN i` | `s0 + NaN i` |
| `NaN` | `±∞` | `+∞ + NaN i` | `+∞ + NaN i` | `+0 + tπ/2 i` |
| `±0` | `NaN` | `NaN + NaN i` | `NaN + π/2 i` | `s0 + NaN i` |
| `NaN` | `±0` | `NaN + t0 i` | `NaN + NaN i` | `NaN + NaN i` |

and `NaN + NaN i` for any other `z` with a `NaN` part.  Where the standard leaves a sign open (a `NaN` real part next to an infinite imaginary part, and
`acosh (±0 + NaN i)`), `NaN` counts as positive.  The value of `acosh (±0 + NaN i)`, which corresponds to that of `acos`, is the one of
C17; C99 had `NaN + NaN i`.

`asinhGaussianRatPrecRound`, `acoshGaussianRatPrecRound` and `atanhGaussianRatPrecRound` are the same for a Gaussian rational; the zero
parts of a rational count as `+0`, and exact zeros in the results are `+0`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (asinReRound asinImRound atanImRound acoshImRound signedBy)

/-- `asinh z`, each part rounded once (`NaN` for a zero precision). -/
def asinhPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (asinImFit false z.im z.re pRe mRe)
      (AzFloat.fitRange (asinReRound z.im.big z.re.big pIm mIm) pIm mIm z.im.signBit)

/-- `acosh z`, each part rounded once (`NaN` for a zero precision). -/
def acoshPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (asinImRound z.re.big z.im.big.abs pRe mRe) pRe mRe true)
      (AzFloat.fitRange (signedBy z.im.isNegZero (acoshImRound z.re.big z.im.big pIm) mIm) pIm mIm z.im.signBit)

/-- `atanh z`, each part rounded once (`NaN` for a zero precision). -/
def atanhPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (atanImRound z.im.big z.re.big pRe mRe) pRe mRe z.re.signBit)
      (atanReFit z.im z.re pIm mIm)

/-- `asinh z` at the larger precision of the parts, to nearest. -/
def asinh (z : AzComplexFloat) : AzComplexFloat :=
  (asinhPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `acosh z` at the larger precision of the parts, to nearest. -/
def acosh (z : AzComplexFloat) : AzComplexFloat :=
  (acoshPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `atanh z` at the larger precision of the parts, to nearest. -/
def atanh (z : AzComplexFloat) : AzComplexFloat :=
  (atanhPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-! ### Gaussian rationals -/

/-- `asinh w`, each part rounded once. -/
def asinhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.asinhGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `acosh w`, each part rounded once. -/
def acoshGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.acoshGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `atanh w`, each part rounded once. -/
def atanhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.atanhGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
