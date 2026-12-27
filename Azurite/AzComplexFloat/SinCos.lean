/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Exp
public import Azurite.AzComplexBigExpFloat.SinCos

@[expose] public section

/-!
# `sin z` and `cos z` on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/SinCos.lean`, each rounded once and fitted into the exponent range:
`sin z = sin a cosh b + i cos a sinh b` and `cos z = cos a cosh b − i sin a sinh b`, with Malachite's special values.

**Signs of zeros.**  A part is `0` only if `sin a` or `sinh b` is the zero of a zero argument.  Its sign is the product of the
signs of the two factors, where an undefined factor counts as positive, except that `sin (−∞)` counts as negative:
`sinCosSign`, `hypSign`.  The cosine is `cosh (−b + ia)`, so its imaginary part has the opposite sign, unless `b` is `NaN`.

**Huge imaginary parts.**  For `|b| > 2^41` a part is first computed at `±2^41`.  That result is far out of the exponent
range, and so is the one at `b`, on the same side, which is not computed (`fitHyp`).
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (sinCosPart negRounded)

/-- The fitted `f b`, for an `f` such as `b ↦ sin a cosh b`; if `b` is beyond `±2^41`, `f` is first tried there. -/
def fitHyp (f : AzBigExpFloat → AzBigExpFloat × Ordering) (b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  if AzBigExpFloat.lt expClamp b then AzFloat.fitFar AzFloat.farOver (f expClamp) (fun _ => f b) p mode
  else if AzBigExpFloat.lt b (-expClamp) then AzFloat.fitFar AzFloat.farOver (f (-expClamp)) (fun _ => f b) p mode
  else AzFloat.fitRange (f b) p mode true

/-- The sign of `sin a` (`sn`) or `cos a` (`true` for positive); an undefined one counts as positive, except `sin (−∞)`. -/
def sinCosSign (sn : Bool) (a : AzFloat) : Bool :=
  if sn then
    if a.isZero then a.signBit
    else if a.big.isFinite then !(AzBigExpFloat.sinPrecRound a.big 1 .Nearest).1.isNegative
    else !decide (a.big = .infinity false)
  else if a.big.isNormal then !(AzBigExpFloat.cosPrecRound a.big 1 .Nearest).1.isNegative
  else true

/-- The sign of `sinh b` (`sh`) or `cosh b`; `NaN` counts as positive. -/
def hypSign (sh : Bool) (b : AzFloat) : Bool := if sh then b.signBit else true

/-- The sign of a part that is an exact zero: the product of the signs of the factors, negated for `ng`; a `NaN` is not
negated (the cosine is `cosh (−b + ia)`, and `−NaN` counts as positive too). -/
def partZeroSign (sn sh ng : Bool) (a b : AzFloat) : Bool := (sinCosSign sn a == hypSign sh b) != (ng && !b.big.isNaN)

/-- The part `f(a) h(b)`, or its negative for `ng`, fitted. -/
def sinCosPartFit (sn sh ng : Bool) (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  let f := fun y =>
    if ng then negRounded (sinCosPart sn sh a.big y p (-mode)) else sinCosPart sn sh a.big y p mode
  if a.big.isFinite && b.big.isNormal && !(sn && a.big.isZero) then fitHyp f b.big p mode
  else AzFloat.fitRange (f b.big) p mode (partZeroSign sn sh ng a b)

/-- `sin z`, each part rounded once (`NaN` for a zero precision). -/
def sinPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPartFit true false false z.re z.im pRe mRe) (sinCosPartFit false true false z.re z.im pIm mIm)

/-- `cos z`, each part rounded once (`NaN` for a zero precision). -/
def cosPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPartFit false false false z.re z.im pRe mRe) (sinCosPartFit true true true z.re z.im pIm mIm)

/-- `sin z` and `cos z`, each as its own function gives it. -/
def sinCosPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinPrecRound z pRe pIm mRe mIm, cosPrecRound z pRe pIm mRe mIm)

/-- `sin z` at the larger precision of the parts, to nearest. -/
def sin (z : AzComplexFloat) : AzComplexFloat :=
  (sinPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `cos z` at the larger precision of the parts, to nearest. -/
def cos (z : AzComplexFloat) : AzComplexFloat :=
  (cosPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `sin z` and `cos z` at the larger precision of the parts, to nearest. -/
def sinCos (z : AzComplexFloat) : AzComplexFloat × AzComplexFloat := (sin z, cos z)

end Azurite.AzComplexFloat
