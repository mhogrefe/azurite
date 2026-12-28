/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvHyp
public import Azurite.AzComplexBigExpFloat.LogBase

@[expose] public section

/-!
# Complex logarithms in a base `β` on `AzComplexFloat`

`log_β z = ln z/ln β` and `log_β (1 + z)`, for the bases of `AzComplexBigExpFloat/LogBase.lean`, each part rounded once and fitted into the exponent
range: `log2PrecRound`, `log10PrecRound`, `logBasePrecRound`, `logBasePow2PrecRound`, `logBaseFloatPrecRound`, `logBaseRatBasePrecRound`, the same names
with `P1` for `1 + z`, and with `GaussianRat` for Gaussian rationals.

**Signed zeros and special values** are those of `ln z` and `ln (1 + z)` (`Ln.lean`), divided by `ln β`:

* the sign of a zero imaginary part of `z` chooses the side of the cut: `log₂ (−1 ± 0i) = 0 ± (π/ln 2) i`, and `log₂ (−0 + 0i) = −∞ + (π/ln 2) i`;
* a zero imaginary part has the sign of that of `z`, and a zero real part is `+0`, or for `log_β (1 + z)` with a zero `z` has the sign of the real part
  of `z`; both signs are opposite for `β < 1`, where `ln β < 0`;
* for `β = 0` and `β = ∞`, `ln β` is infinite: the logarithm of a finite `z ≠ 0` is `0`, with the same signs; the real part is `NaN` for `z = 0` and for an
  infinite `z`;
* for `β = 1`, `β < 0` and `β = NaN` the result is `NaN + NaN i`.  (The real functions have `±∞` for `β = 1`, but there is no such limit here.)

The zero parts of a Gaussian rational count as `+0`, and so do exact zeros in its logarithm.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (LogBaseKind logInRe logInIm logInRat signedBy)

/-- The point above or on the real axis whose angle is that of `z`, or of `conj z` for a negative imaginary part: `−0 ± 0i` counts as `−1 ± 0i`. -/
def logUpper (plus : Bool) (z : AzComplexFloat) : AzComplexBigExpFloat :=
  ⟨if !plus && z.im.isZero && z.re.isNegZero then -.one else z.re.big, z.im.big.abs⟩

/-- `log_β z`, or `log_β (1 + z)` for `plus`, each part rounded once (`NaN` for a zero precision). -/
def logIn (B : LogBaseKind) (plus : Bool) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (logInRe B plus z.toBig pRe mRe) pRe mRe ((!(plus && z.isZero) || z.re.signBit) != B.below))
      (AzFloat.fitRange (signedBy (!z.im.signBit) (logInIm B plus (logUpper plus z) pIm) mIm) pIm mIm (z.im.signBit != B.below))

/-- `log₂` of `z`, each part rounded once. -/
def log2PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 1) false z pRe pIm mRe mIm

/-- `log₂` of `1 + z`, each part rounded once. -/
def log2P1PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 1) true z pRe pIm mRe mIm

/-- `log₂` of a Gaussian rational `w`, each part rounded once. -/
def log2GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.pow2 1) w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log₂` of `1 + w` for a Gaussian rational `w`, each part rounded once. -/
def log2P1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.pow2 1) (1 + w) pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log₂` of `z` at the larger precision of the parts, to nearest. -/
def log2 (z : AzComplexFloat) : AzComplexFloat := (log2PrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `log₂` of `1 + z` at the larger precision of the parts, to nearest. -/
def log2P1 (z : AzComplexFloat) : AzComplexFloat := (log2P1PrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `log₁₀` of `z`, each part rounded once. -/
def log10PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat 10) false z pRe pIm mRe mIm

/-- `log₁₀` of `1 + z`, each part rounded once. -/
def log10P1PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat 10) true z pRe pIm mRe mIm

/-- `log₁₀` of a Gaussian rational `w`, each part rounded once. -/
def log10GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.nat 10) w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log₁₀` of `1 + w` for a Gaussian rational `w`, each part rounded once. -/
def log10P1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.nat 10) (1 + w) pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log₁₀` of `z` at the larger precision of the parts, to nearest. -/
def log10 (z : AzComplexFloat) : AzComplexFloat := (log10PrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `log₁₀` of `1 + z` at the larger precision of the parts, to nearest. -/
def log10P1 (z : AzComplexFloat) : AzComplexFloat := (log10P1PrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `log_b` for a natural base `b` of `z`, each part rounded once. -/
def logBasePrecRound (z : AzComplexFloat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat b) false z pRe pIm mRe mIm

/-- `log_b` for a natural base `b` of `1 + z`, each part rounded once. -/
def logBaseP1PrecRound (z : AzComplexFloat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.nat b) true z pRe pIm mRe mIm

/-- `log_b` for a natural base `b` of a Gaussian rational `w`, each part rounded once. -/
def logBaseGaussianRatPrecRound (w : AzGaussianRat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.nat b) w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_b` for a natural base `b` of `1 + w` for a Gaussian rational `w`, each part rounded once. -/
def logBaseP1GaussianRatPrecRound (w : AzGaussianRat) (b : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.nat b) (1 + w) pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_{2^k}` of `z`, each part rounded once. -/
def logBasePow2PrecRound (z : AzComplexFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 k) false z pRe pIm mRe mIm

/-- `log_{2^k}` of `1 + z`, each part rounded once. -/
def logBasePow2P1PrecRound (z : AzComplexFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.pow2 k) true z pRe pIm mRe mIm

/-- `log_{2^k}` of a Gaussian rational `w`, each part rounded once. -/
def logBasePow2GaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.pow2 k) w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_{2^k}` of `1 + w` for a Gaussian rational `w`, each part rounded once. -/
def logBasePow2P1GaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.pow2 k) (1 + w) pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_b` for a float base `b` of `z`, each part rounded once. -/
def logBaseFloatPrecRound (z : AzComplexFloat) (b : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.float b.big) false z pRe pIm mRe mIm

/-- `log_b` for a float base `b` of `1 + z`, each part rounded once. -/
def logBaseFloatP1PrecRound (z : AzComplexFloat) (b : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.float b.big) true z pRe pIm mRe mIm

/-- `log_b` for a float base `b` of a Gaussian rational `w`, each part rounded once. -/
def logBaseFloatGaussianRatPrecRound (w : AzGaussianRat) (b : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.float b.big) w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_b` for a float base `b` of `1 + w` for a Gaussian rational `w`, each part rounded once. -/
def logBaseFloatP1GaussianRatPrecRound (w : AzGaussianRat) (b : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.float b.big) (1 + w) pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_b` for a rational base `b` of `z`, each part rounded once. -/
def logBaseRatBasePrecRound (z : AzComplexFloat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.rat b) false z pRe pIm mRe mIm

/-- `log_b` for a rational base `b` of `1 + z`, each part rounded once. -/
def logBaseRatBaseP1PrecRound (z : AzComplexFloat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := logIn (.rat b) true z pRe pIm mRe mIm

/-- `log_b` for a rational base `b` of a Gaussian rational `w`, each part rounded once. -/
def logBaseRatBaseGaussianRatPrecRound (w : AzGaussianRat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.rat b) w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `log_b` for a rational base `b` of `1 + w` for a Gaussian rational `w`, each part rounded once. -/
def logBaseRatBaseP1GaussianRatPrecRound (w : AzGaussianRat) (b : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (logInRat (.rat b) (1 + w) pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
