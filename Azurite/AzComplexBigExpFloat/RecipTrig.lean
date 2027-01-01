/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipTrigParts
public import Azurite.AzComplexBigExpFloat.SinCos
public import Azurite.AzBigExpFloat.Sec
public import Azurite.AzBigExpFloat.Csc
public import Azurite.AzBigExpFloat.Cot
public import Azurite.AzBigExpFloat.Sech
public import Azurite.AzBigExpFloat.Csch
public import Azurite.AzBigExpFloat.Coth

@[expose] public section

/-!
# `sec z`, `csc z` and `cot z`

`sec z = 1/cos z`, `csc z = 1/sin z` and `cot z = cos z/sin z` (DLMF 4.14.5–4.14.7).  For `z = a + ib`

  `sec z = (cos a cosh b + i sin a sinh b) / (cos² a + sinh² b)`,
  `csc z = (sin a cosh b − i cos a sinh b) / (sin² a + sinh² b)`,
  `cot z = (sin a cos a − i sinh b cosh b) / (sin² a + sinh² b)`.

`secPrecRound`, `cscPrecRound` and `cotPrecRound` round the two parts independently, each once, with the comparisons with the
exact values.  A part is a real function if `a = 0` or `b = 0`, and one of `RecipTrigParts.lean` for other finite numbers.

Special values, in this order (`AzComplexFloat/RecipTrig.lean` has a table, with the signs of zeros):

1. `csc 0` and `cot 0` are `NaN` in both parts, as `1/0` is.
2. For `b = ±∞`, `sec z = csc z = 0`, and `cot z = ∓i`, exactly, whatever `a` is.
3. A part with a zero factor (`sin 0`, `sinh 0`) is `0`, even if the other number is infinite or undefined.
4. Otherwise a part is `NaN` if `a` or `b` is `NaN` or `a` is infinite.

`Equiv/RecipTrig.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- A part of `sec (a + ib)`, or of `csc (a + ib)` for `cs` (the negative of the imaginary one), by the rules. -/
def recipRulePart (cs im : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if cs && a.isZero && b.isZero then (.nan, .eq)
  else if b.isInfinite || ((cs != im) && a.isZero) || (im && b.isZero) then (.zero, .eq)
  else if b.isZero then if cs then AzBigExpFloat.cscPrecRound a p mode else AzBigExpFloat.secPrecRound a p mode
  else if a.isZero then if cs then AzBigExpFloat.cschPrecRound b p mode else AzBigExpFloat.sechPrecRound b p mode
  else if h : a.isNormal = true ∧ b.isNormal = true then recipPartRound cs im a b h.1 h.2 p mode
  else (.nan, .eq)

/-- The real part of `cot (a + ib)`, or the negative of the imaginary part, by the rules. -/
def cotRulePart (im : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if a.isZero && b.isZero then (.nan, .eq)
  else if im then
    if b.isZero then (.zero, .eq)
    else if a.isZero || b.isInfinite then AzBigExpFloat.cothPrecRound b p mode
    else if h : a.isNormal = true ∧ b.isNormal = true then cotPartRound true a b h.1 h.2 p mode
    else (.nan, .eq)
  else if a.isZero || b.isInfinite then (.zero, .eq)
  else if b.isZero then AzBigExpFloat.cotPrecRound a p mode
  else if h : a.isNormal = true ∧ b.isNormal = true then cotPartRound false a b h.1 h.2 p mode
  else (.nan, .eq)

/-- `sec z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def secPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRulePart false false z.re z.im pRe mRe) (recipRulePart false true z.re z.im pIm mIm)

/-- `csc z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cscPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRulePart true false z.re z.im pRe mRe) (negRounded (recipRulePart true true z.re z.im pIm (-mIm)))

/-- `cot z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cotPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cotRulePart false z.re z.im pRe mRe) (negRounded (cotRulePart true z.re z.im pIm (-mIm)))

end Azurite.AzComplexBigExpFloat
