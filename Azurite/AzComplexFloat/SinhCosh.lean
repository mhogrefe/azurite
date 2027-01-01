/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.SinCos

@[expose] public section

/-!
# `sinh z` and `cosh z` on `AzComplexFloat`

The parts are the fitted products of `AzComplexFloat/SinCos.lean` (`sinCosPartFit`) with the imaginary part of `z` in the
trigonometric and the real part in the hyperbolic factor: `sinh z = sinh a cos b + i cosh a sin b` and
`cosh z = cosh a cos b + i sinh a sin b`.  The sign of a part that is an exact zero is the product of the signs of the factors
(`partZeroSign`).
-/

namespace Azurite.AzComplexFloat

/-- `sinh z`, each part rounded once (`NaN` for a zero precision). -/
def sinhPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPartFit false true false z.im z.re pRe mRe) (sinCosPartFit true false false z.im z.re pIm mIm)

/-- `cosh z`, each part rounded once (`NaN` for a zero precision). -/
def coshPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPartFit false false false z.im z.re pRe mRe) (sinCosPartFit true true false z.im z.re pIm mIm)

/-- `sinh z` and `cosh z`, each as its own function gives it. -/
def sinhCoshPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinhPrecRound z pRe pIm mRe mIm, coshPrecRound z pRe pIm mRe mIm)

/-- `sinh z` at the larger precision of the parts, to nearest. -/
def sinh (z : AzComplexFloat) : AzComplexFloat :=
  (sinhPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `cosh z` at the larger precision of the parts, to nearest. -/
def cosh (z : AzComplexFloat) : AzComplexFloat :=
  (coshPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `sinh z` and `cosh z` at the larger precision of the parts, to nearest. -/
def sinhCosh (z : AzComplexFloat) : AzComplexFloat × AzComplexFloat := (sinh z, cosh z)

end Azurite.AzComplexFloat
