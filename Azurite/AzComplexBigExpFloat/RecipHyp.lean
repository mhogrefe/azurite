/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipTrigGaussianRat

@[expose] public section

/-!
# `sech z`, `csch z` and `coth z`

`sech z = 1/cosh z`, `csch z = 1/sinh z` and `coth z = cosh z/sinh z` (DLMF 4.28.5–4.28.7).  For `z = a + ib`

  `sech z = (cosh a cos b − i sinh a sin b) / (sinh² a + cos² b)`,
  `csch z = (sinh a cos b − i cosh a sin b) / (sinh² a + sin² b)`,
  `coth z = (sinh a cosh a − i sin b cos b) / (sinh² a + sin² b)`.

`sechPrecRound`, `cschPrecRound` and `cothPrecRound` round the two parts independently, each once, with the comparisons with the
exact values; `sechGaussianRatPrecRound`, `cschGaussianRatPrecRound` and `cothGaussianRatPrecRound` do so for a Gaussian rational, which
is not rounded first.  Up to signs the parts are those of `sec`, `csc` and `cot` with `a` and `b` exchanged, so they are
the parts of `RecipTrig.lean` and `RecipTrigGaussianRat.lean`, with the same rules for special values
(`AzComplexFloat/RecipHyp.lean` has a table).

`Equiv/RecipHyp.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- `sech z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def sechPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRulePart false false z.im z.re pRe mRe) (negRounded (recipRulePart false true z.im z.re pIm (-mIm)))

/-- `csch z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cschPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRulePart true true z.im z.re pRe mRe) (negRounded (recipRulePart true false z.im z.re pIm (-mIm)))

/-- `coth z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cothPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cotRulePart true z.im z.re pRe mRe) (negRounded (cotRulePart false z.im z.re pIm (-mIm)))

/-! ### Gaussian rationals -/

/-- `sech w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def sechGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPart false false w.im w.re pRe mRe) (negRounded (recipRatPart false true w.im w.re pIm (-mIm)))

/-- `csch w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cschGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPart true true w.im w.re pRe mRe) (negRounded (recipRatPart true false w.im w.re pIm (-mIm)))

/-- `coth w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cothGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cotRatPart true w.im w.re pRe mRe) (negRounded (cotRatPart false w.im w.re pIm (-mIm)))

end Azurite.AzComplexBigExpFloat
