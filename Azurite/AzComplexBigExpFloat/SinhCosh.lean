/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.SinCos

@[expose] public section

/-!
# `sinh z` and `cosh z`

For `z = a + ib`,

  `sinh z = sinh a cos b + i cosh a sin b`,  `cosh z = cosh a cos b + i sinh a sin b`.

`sinhPrecRound z pRe pIm mRe mIm` and `coshPrecRound z pRe pIm mRe mIm` round the two parts independently, each once, with the
comparisons with the exact values; `sinhCoshPrecRound` returns both results.  The parts are the products of `SinCos.lean`
(`sinCosPart`) with `b` in the trigonometric and `a` in the hyperbolic factor, with the same rules for special values.

`Equiv/SinhCosh.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- `sinh z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def sinhPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPart false true z.im z.re pRe mRe) (sinCosPart true false z.im z.re pIm mIm)

/-- `cosh z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def coshPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosPart false false z.im z.re pRe mRe) (sinCosPart true true z.im z.re pIm mIm)

/-- `sinh z` and `cosh z`, each as its own function gives it. -/
def sinhCoshPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinhPrecRound z pRe pIm mRe mIm, coshPrecRound z pRe pIm mRe mIm)

end Azurite.AzComplexBigExpFloat
