/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvHyp
public import Azurite.AzComplexBigExpFloat.InvRecip

@[expose] public section

/-!
# `acsc z`, `asec z`, `acot z`, `acsch z`, `asech z` and `acoth z` on `AzComplexFloat`

The principal values of DLMF 4.23.7–4.23.9 and 4.37.7–4.37.9, `asin (1/z)`, `acos (1/z)`, `atan (1/z)`, `asinh (1/z)`, `acosh (1/z)` and
`atanh (1/z)`, without rounding `1/z`.  The parts are those of `AzComplexBigExpFloat/InvRecip.lean`, each rounded once and fitted into the
exponent range.

**Branch cuts.**  The sign of a zero chooses the side: that of `b` for the cuts on the real axis (`acsc`, `asec` and `acoth` for `|a| < 1`,
`asech` for `a < 0` and `a > 1`), that of `a` for those on the imaginary axis (`acot` and `acsch` for `|b| < 1`).  So
`asec (1/2 ± 0i) = 0 ± i arcosh 2` and `acot (±0 + i/2) = ±π/2 − i artanh (1/2)`.

**Special values** for `z = a + bi`.  `s` and `t` are the signs of `a` and `b`, also for zeros; "any" includes `NaN`.

| `z` | `acsc z` | `asec z` | `acot z` | `acsch z` | `asech z` | `acoth z` |
|---|---|---|---|---|---|---|
| `+0 ± 0i` | `π/2 − t∞ i` | `+0 + t∞ i` | `π/2 − t0 i` | `+∞ − t0 i` | `+∞ − t0 i` | `+0 − tπ/2 i` |
| `−0 ± 0i` | `−π/2 − t∞ i` | `π + t∞ i` | `−π/2 − t0 i` | `−∞ − t0 i` | `+∞ − tπ i` | `−0 − tπ/2 i` |
| `±∞`, any or any, `±∞` | `s0 − t0 i` | `π/2 + t0 i` | `s0 − t0 i` | `s0 − t0 i` | `+0 − tπ/2 i` | `s0 − t0 i` |
| `±0`, `NaN` | `s0 + NaN i` | `π/2 + NaN i` | `NaN + NaN i` | `NaN + NaN i` | `NaN − π/2 i` | `s0 + NaN i` |
| `NaN`, `±0` | `NaN + NaN i` | `NaN + NaN i` | `NaN − t0 i` | `NaN − t0 i` | `NaN + NaN i` | `NaN + NaN i` |
| `±0 ± i` | | | `s0 − t∞ i` | | | |
| `±1 ± 0i` | | | | | | `s∞ − t0 i` |

and `NaN + NaN i` for any other `z` with a `NaN` part.  A `NaN` counts as positive.  These are the values of the functions at `1/z`
(`AzComplexFloat/InvTrig.lean` and `AzComplexFloat/InvHyp.lean`), where `1/z` is `s0 − t0 i` if a part of `z` is infinite, `s∞ − t0 i` for
`z = s0 + t0 i`, and has a zero part if `z` has one next to a `NaN`.  So a zero has the direction of its argument, `0` or `±π`, as in `ln` and
`atan2`, and the values are those next to `0` on each side of the cuts.  (The quotient `1/(±0 ± 0i)` itself is `±∞ + NaN i`.)

The versions for a Gaussian rational are the same; the zero parts of a rational count as `+0`, but exact zeros in the results are `+0`:
`acsch 0 = asech 0 = ∞ + 0i`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (recipAsinReRound recipAcosReRound recipAsinImRound recipAtanReRound recipAtanImRound asechImRound signedBy
  negRounded)

/-- The imaginary part of `asin (z/|z|²)`, or for `neg` its negative, fitted. -/
def recipAsinImFit (neg : Bool) (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (signedBy (neg != b.isNegZero) (recipAsinImRound a.big b.big p) mode) p mode (neg != b.signBit)

/-- The real part of `atan (z/|z|²)`, or for `neg` its negative, fitted. -/
def recipAtanReFit (neg : Bool) (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (signedBy (neg != a.isNegZero) (recipAtanReRound a.big b.big p) mode) p mode (neg != a.signBit)

/-- `acsc z`, each part rounded once (`NaN` for a zero precision). -/
def acscPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.re.isZero && z.im.isZero then pair (AzFloat.fitRange (AzBigExpFloat.signedRound z.re.signBit AzBigExpFloat.piDiv2PrecRound pRe mRe) pRe mRe true)
      (.infinity (!z.im.signBit), .eq)
    else
      pair (AzFloat.fitRange (recipAsinReRound z.re.big z.im.big pRe mRe) pRe mRe z.re.signBit)
        (recipAsinImFit true z.re z.im pIm mIm)

/-- `asec z`, each part rounded once (`NaN` for a zero precision). -/
def asecPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.re.isZero && z.im.isZero then pair (if z.re.signBit then (.posZero, .eq) else AzFloat.fitRange (AzBigExpFloat.piPrecRound pRe mRe) pRe mRe true)
      (.infinity z.im.signBit, .eq)
    else
      pair (AzFloat.fitRange (recipAcosReRound z.re.big z.im.big pRe mRe) pRe mRe true)
        (recipAsinImFit false z.re z.im pIm mIm)

/-- `acot z`, each part rounded once (`NaN` for a zero precision). -/
def acotPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipAtanReFit false z.re z.im pRe mRe)
      (AzFloat.fitRange (negRounded (recipAtanImRound z.re.big z.im.big pIm (-mIm))) pIm mIm (!z.im.signBit))

/-- `acsch z`, each part rounded once (`NaN` for a zero precision). -/
def acschPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.re.isZero && z.im.isZero then pair (.infinity z.re.signBit, .eq) (.zero (!z.im.signBit), .eq)
    else
      pair (recipAsinImFit false z.im z.re pRe mRe)
        (AzFloat.fitRange (negRounded (recipAsinReRound z.im.big z.re.big pIm (-mIm))) pIm mIm (!z.im.signBit))

/-- `asech z`, each part rounded once (`NaN` for a zero precision). -/
def asechPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.re.isZero && z.im.isZero then pair (.infinity true, .eq) (if z.re.signBit then (.zero (!z.im.signBit), .eq)
      else AzFloat.fitRange (AzBigExpFloat.signedRound (!z.im.signBit) AzBigExpFloat.piPrecRound pIm mIm) pIm mIm true)
    else
      pair (AzFloat.fitRange (recipAsinImRound z.re.big z.im.big.abs pRe mRe) pRe mRe true)
        (AzFloat.fitRange (signedBy z.im.isNegZero (asechImRound z.re.big z.im.big pIm) mIm) pIm mIm (!z.im.signBit))

/-- `acoth z`, each part rounded once (`NaN` for a zero precision). -/
def acothPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (recipAtanImRound z.im.big z.re.big pRe mRe) pRe mRe z.re.signBit)
      (recipAtanReFit true z.im z.re pIm mIm)

/-- `acsc z` at the larger precision of the parts, to nearest. -/
def acsc (z : AzComplexFloat) : AzComplexFloat :=
  (acscPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `asec z` at the larger precision of the parts, to nearest. -/
def asec (z : AzComplexFloat) : AzComplexFloat :=
  (asecPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `acot z` at the larger precision of the parts, to nearest. -/
def acot (z : AzComplexFloat) : AzComplexFloat :=
  (acotPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `acsch z` at the larger precision of the parts, to nearest. -/
def acsch (z : AzComplexFloat) : AzComplexFloat :=
  (acschPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `asech z` at the larger precision of the parts, to nearest. -/
def asech (z : AzComplexFloat) : AzComplexFloat :=
  (asechPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `acoth z` at the larger precision of the parts, to nearest. -/
def acoth (z : AzComplexFloat) : AzComplexFloat :=
  (acothPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-! ### Gaussian rationals -/

/-- `acsc w`, each part rounded once. -/
def acscGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.acscGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `asec w`, each part rounded once. -/
def asecGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.asecGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `acot w`, each part rounded once. -/
def acotGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.acotGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `acsch w`, each part rounded once. -/
def acschGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w = 0 then pair (.infinity true, .eq) (.posZero, .eq)
  else fitC (AzComplexBigExpFloat.acschGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `asech w`, each part rounded once. -/
def asechGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.asechGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `acoth w`, each part rounded once. -/
def acothGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.acothGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
