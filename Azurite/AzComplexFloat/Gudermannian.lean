/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Tan
public import Azurite.AzComplexFloat.InvHyp
public import Azurite.AzComplexBigExpFloat.Gudermannian

@[expose] public section

/-!
# The Gudermannian function and its inverse on `AzComplexFloat`

`gd z = 2 arctan (tanh (z/2))` and `gd⁻¹ z = 2 arctanh (tan (z/2))`.  The parts are those of `AzComplexBigExpFloat/Gudermannian.lean`, each
rounded once and fitted into the exponent range.  `gd⁻¹ (x + yi) = v + ui` where `u + vi = gd (y + xi)`.

**Branch cuts.**  On the cuts `iy` with `cos y < 0` of `gd` the sign of the zero real part chooses the side: `gd (±0 + 2i) = ±π + i artanh (sin 2)`.
On the cuts of `gd⁻¹`, the real numbers `x` with `cos x < 0`, that of the imaginary part does: `gd⁻¹ (2 ± 0i) = artanh (sin 2) ± πi`.

**Special values** of `gd (x + yi)`, for signs `s` and `t`; "any" includes `NaN`, and `sin (±∞)` counts as `±1` and `sin NaN` as `1`:

| `x` | `y` | `gd (x + yi)` |
|---|---|---|
| `s0` | finite, `cos y > 0` | `s0 + i artanh (sin y)` |
| `s0` | finite, `cos y < 0` | `sπ + i artanh (sin y)` |
| finite | `t0` | `gd x + t0 i` |
| `s∞` | any | `sπ/2 + 0i`, the zero with the sign of `sin y` |
| `NaN` | `t0` | `NaN + t0 i` |
| finite | `±∞` or `NaN` | `NaN + NaN i` |
| `NaN` | not `±0` | `NaN + NaN i` |

So `gd (conj z) = conj (gd z)` and `gd (−z) = −gd z`, also for infinities and signed zeros, and the same for `gd⁻¹`.

**Huge real parts.**  The imaginary part of `gd (x + yi)` is about `2 sin y e^(−|x|)`.  For `|x| > 2^41` it is first computed at `±2^41`, which
is far below the exponent range already (`fitDecay`).
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (gdArgPart gdLogPart signedBy)

/-- The real part of `gd (x + yi)`, fitted. -/
def gdArgFit (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (signedBy x.isNegZero (gdArgPart x.big y.big p) mode) p mode x.signBit

/-- The imaginary part of `gd (x + yi)`, fitted. -/
def gdLogFit (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  if x.big.isNormal && y.big.isNormal then fitDecay (fun u => gdLogPart u y.big p mode) x.big p mode
  else AzFloat.fitRange (gdLogPart x.big y.big p mode) p mode (sinCosSign true y)

/-- **`gd z`**, each part rounded once (`NaN` for a zero precision). -/
def gdPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (gdArgFit z.re z.im pRe mRe) (gdLogFit z.re z.im pIm mIm)

/-- **`gd⁻¹ z`**, each part rounded once (`NaN` for a zero precision). -/
def gdInvPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (gdLogFit z.im z.re pRe mRe) (gdArgFit z.im z.re pIm mIm)

/-- `gd z` at the larger precision of the parts, to nearest. -/
def gd (z : AzComplexFloat) : AzComplexFloat := (gdPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `gd⁻¹ z` at the larger precision of the parts, to nearest. -/
def gdInv (z : AzComplexFloat) : AzComplexFloat := (gdInvPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- **`gd w`** for a Gaussian rational, each part rounded once; exact zeros are `+0`, and so are the zeros of `w`. -/
def gdGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.gdGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`gd⁻¹ w`** for a Gaussian rational, each part rounded once; exact zeros are `+0`, and so are the zeros of `w`. -/
def gdInvGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.gdInvGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
