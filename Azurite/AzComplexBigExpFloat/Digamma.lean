/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaNear
public import Azurite.AzComplexBigExpFloat.LnGamma
public import Azurite.AzBigExpFloat.Digamma
public import Azurite.AzBigExpFloat.PiConstants

@[expose] public section

/-!
# The complex digamma function

`digammaPrecRound z pRe pIm mRe mIm` is `ψ(z) = Γ′(z)/Γ(z)` (DLMF §5.2(i)) with the real part rounded to `(pRe, mRe)` and the
imaginary part to `(pIm, mIm)`, each once.

**Method.**  On the real axis the real part is the real function `ψ(x)` and the imaginary part is `0`.  `ψ(conj z) = conj ψ(z)` off the
real axis, so the imaginary part of `z` is taken positive.  Then each part is rounded by Ziv's loop on the brackets of
`DigammaNear.lean`: the enclosure of `DigammaBracket.lean` (the asymptotic series after a shift; the reflection formula for
`Re z < 1/2`), and a bracket from the real functions `ψ` and `ψ′` next to the real axis.

**Fuel.**  It is not known whether a part of `ψ(a + ib)`, `b ≠ 0`, can be a rounding boundary, so the loops have fuel, as for the real
function: `digammaPrecRoundFuel` takes the numbers of doublings of the working precision for the two parts, and `digammaPrecRound`
uses `zivDefaultFuel`.  A part is the correctly rounded value, or `NaN` if the fuel runs out (`Equiv/Digamma.lean`).  Enough fuel
gives the correctly rounded value unless a part of the exact value is a rounding boundary (`digammaPrecRoundFuel_complete`).

Next to a pole `−n` the parts of `ψ(z)` are those of `−1/(z + n)` up to a bounded term, and for a large real part the imaginary
part is next to `b/a`; these can be floats, and special brackets decide the rounding there (`cpsiPole?`, `cpsiLargeIm?` in
`DigammaNear.lean`).  The working precision does not grow with the exponents of the argument (`cpsiPrec`), no long integer is formed
for an integer real part, and for an imaginary part beyond the working precision the reflection formula needs no hyperbolic function
(`cpsiBigB`), so exponents of `10^22` cost no more than small ones.

**Special values.**

* `NaN + NaN i` if a part of `z` is `NaN`.
* **The real axis**, `Im z = 0`: the real part is the real function `ψ(x)` (`AzBigExpFloat.digammaPrecRound`) and the imaginary part
  is `0`; `NaN + NaN i` where the real function is `NaN` (the poles `0, −1, −2, …` and `−∞`).  `ψ(+∞) = +∞ + 0i`.
* `Im z = ±∞` with a finite `Re z`: `+∞ ± (π/2) i`, the limit of `Log z`, the imaginary part correctly rounded.
* `Re z = +∞` with a finite `Im z ≠ 0`: `+∞ + 0i`.
* `Re z = −∞` with a finite `Im z ≠ 0`, where `ψ` has no limit, and two infinite parts: `NaN + NaN i`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `ψ(a + ib)` for finite `a` and `b > 0`**: Ziv's loop on `cpsiApprox`. -/
def digammaUpper (im : Bool) (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoop (cpsiApprox im a b p mode) p mode fuel (p + zivGuardBits)

/-- Whether the real function `ψ` has a value at `a`: not at `NaN`, `−∞`, `0` and the negative integers. -/
def digammaAxisDefined (a : AzBigExpFloat) : Bool :=
  match a with
  | .nan => false
  | .infinity s => s
  | .zero => false
  | .finite s e q m hv => s || !isInteger (.finite s e q m hv)

/-- A part of `ψ(z)` for `z` off the real axis with an infinite part. -/
def digammaInf (im : Bool) (z : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.re.isFinite then
    if im then (if z.im.isNegative then negRounded (piDiv2PrecRound p (-mode)) else piDiv2PrecRound p mode)
    else (.infinity true, .eq)
  else if z.im.isFinite && isPosInf z.re then
    if im then (.zero, .eq) else (.infinity true, .eq)
  else (.nan, .eq)

/-- **A part of `ψ(z)`** with the fuel of its loop. -/
def digammaPart (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.isNaN then (.nan, .eq)
  else if z.im.isZero then
    if digammaAxisDefined z.re then
      if im then (.zero, .eq) else AzBigExpFloat.digammaPrecRoundFuel fuel z.re p mode
    else (.nan, .eq)
  else if !z.isFinite then digammaInf im z p mode
  else if z.im.isNegative then
    if im then negRounded (digammaUpper true fuel z.re (-z.im) p (-mode)) else digammaUpper false fuel z.re (-z.im) p mode
  else digammaUpper im fuel z.re z.im p mode

/-- `ψ(z)` with the fuel of the loops of the two parts explicit. -/
def digammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (digammaPart false fuel.1 z pRe mRe) (digammaPart true fuel.2 z pIm mIm)

/-- **`ψ(z)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, or in a part
whose fuel runs out). -/
def digammaPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  digammaPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) z pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
