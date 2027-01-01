/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.SinCosParts
public import Azurite.AzComplexBigExpFloat.Exp
public import Azurite.AzBigExpFloat.Sinh
public import Azurite.AzBigExpFloat.Cosh

@[expose] public section

/-!
# `sin z` and `cos z`

For `z = a + ib`,

  `sin z = sin a cosh b + i cos a sinh b`,  `cos z = cos a cosh b − i sin a sinh b`.

`sinPrecRound z pRe pIm mRe mIm` and `cosPrecRound z pRe pIm mRe mIm` round the two parts independently, each once, with the
comparisons with the exact values; `sinCosPrecRound` returns both results.  Each part is a product `f(a) h(b)` of a
trigonometric and a hyperbolic factor (`sinCosPart`): a real function if `a = 0` or `b = 0`, and `trigHypPart`
(`SinCosParts.lean`) for other finite numbers.

Special values (Malachite's, without the signs of zeros).  The factors have the values of the real functions, so the sine and
cosine of an infinity or a `NaN` are undefined.

1. A zero factor (`sin 0`, `sinh 0`) makes the part `0`, even if the other factor is infinite or undefined.
2. Otherwise, if the trigonometric factor is undefined, the part is `NaN`; but if `b` is infinite, the part with the cosine is
   infinite, with the sign of its hyperbolic factor.
3. Otherwise the part is the product: `NaN` if `b` is `NaN`, and infinite with the sign of the product if `b` is infinite.

`Equiv/SinCos.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- The negative of a rounded number. -/
def negRounded (r : AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering := (-r.1, r.2.swap)

/-- `sin a` or `cos a`, rounded. -/
def trigRound (sn : Bool) (a : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if sn then AzBigExpFloat.sinPrecRound a p mode else AzBigExpFloat.cosPrecRound a p mode

/-- `sinh b` or `cosh b`, rounded. -/
def hypRound (sh : Bool) (b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if sh then AzBigExpFloat.sinhPrecRound b p mode else AzBigExpFloat.coshPrecRound b p mode

/-- The part `f(a) h(b)`, `f` the sine (`sn`) or the cosine, `h` the hyperbolic sine (`sh`) or cosine, by the rules. -/
def sinCosPart (sn sh : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if (sn && a.isZero) || (sh && b.isZero) then (.zero, .eq)
  else if a.isFinite then
    if b.isNaN then (.nan, .eq)
    else if b.isInfinite then
      infWithSign fun q m => if sh && b.isNegative then negRounded (trigRound sn a q (-m)) else trigRound sn a q m
    else if b.isZero then trigRound sn a p mode
    else if a.isZero then hypRound sh b p mode
    else if h : a.isNormal = true ∧ b.isNormal = true then trigHypPart sn sh a b h.1 h.2 p mode
    else (.nan, .eq)
  else if !sn && b.isInfinite then (.infinity (!sh || !b.isNegative), .eq)
  else (.nan, .eq)

/-- `sin z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def sinPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPart true false z.re z.im pRe mRe) (sinCosPart false true z.re z.im pIm mIm)

/-- `cos z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cosPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPart false false z.re z.im pRe mRe) (negRounded (sinCosPart true true z.re z.im pIm (-mIm)))

/-- `sin z` and `cos z`, each as its own function gives it. -/
def sinCosPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinPrecRound z pRe pIm mRe mIm, cosPrecRound z pRe pIm mRe mIm)

end Azurite.AzComplexBigExpFloat
