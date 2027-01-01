/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ExpParts
public import Azurite.AzBigExpFloat.Exp
public import Azurite.AzBigExpFloat.ExpM1

@[expose] public section

/-!
# `e^z` and `e^z − 1`

`expPrecRound z pRe pIm mRe mIm` and `expM1PrecRound z pRe pIm mRe mIm` round the two parts of `e^z`
and of `e^z − 1` independently, each once, with the comparisons against the exact values.  For a
finite `z = a + ib` with `b ≠ 0` the parts are `expRePrecRound`, `expImPrecRound` and
`expM1RePrecRound` (`ExpParts.lean`).

Special values (Malachite's, those of `cexp` in Annex G of the C99 standard without the signs of
zeros):

* `f(a) = e^a` (or `e^a − 1`) with the imaginary part `0`, even if `a` is `NaN`;
* `f(−∞ + bi) = 0` (or `−1`), even if `b` is `NaN` or infinite;
* `f(∞ + bi) = ±∞ ± ∞i` with the signs of `cos b` and `sin b` for a finite `b ≠ 0`, and `∞ + NaN i`
  for the other `b ≠ 0`;
* `NaN` in both parts in all other cases where `a` or `b` is `NaN` or `b` is infinite.

`Equiv/Exp.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

/-- `±∞` with the sign of the value that `f` rounds (which must not be `0`): the sum of its roundings
down and up at one bit has that sign. -/
def infWithSign (f : Nat → RoundingMode → AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering :=
  infDiff (f 1 .Floor).1 (-(f 1 .Ceiling).1)

/-- `f(∞ + bi)` for `b ≠ 0`. -/
def expAtTop (b : AzBigExpFloat) : Rounded :=
  if b.isFinite then
    pair (infWithSign (AzBigExpFloat.cosPrecRound b)) (infWithSign (AzBigExpFloat.sinPrecRound b))
  else (⟨.infinity true, .nan⟩, .eq, .eq)

/-- `e^z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def expPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.im = .zero then pair (AzBigExpFloat.expPrecRound z.re pRe mRe) (.zero, .eq)
    else if z.re = .infinity false then (zero, .eq, .eq)
    else if z.re = .infinity true then expAtTop z.im
    else if hz : z.re.isFinite = true ∧ z.im.isNormal = true then
      pair (AzBigExpFloat.expRePrecRound z.re z.im hz.1 hz.2 pRe mRe)
        (AzBigExpFloat.expImPrecRound z.re z.im hz.1 hz.2 pIm mIm)
    else (nan, .eq, .eq)

/-- `e^z − 1`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def expM1PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.im = .zero then pair (AzBigExpFloat.expM1PrecRound z.re pRe mRe) (.zero, .eq)
    else if z.re = .infinity false then
      pair (AzBigExpFloat.expM1PrecRound z.re pRe mRe) (.zero, .eq)
    else if z.re = .infinity true then expAtTop z.im
    else if hz : z.re.isFinite = true ∧ z.im.isNormal = true then
      pair (AzBigExpFloat.expM1RePrecRound z.re z.im hz.1 hz.2 pRe mRe)
        (AzBigExpFloat.expImPrecRound z.re z.im hz.1 hz.2 pIm mIm)
    else (nan, .eq, .eq)

end Azurite.AzComplexBigExpFloat
