/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.RecipTrig
public import Azurite.AzComplexBigExpFloat.RecipHyp

@[expose] public section

/-!
# `sech z`, `csch z` and `coth z` on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/RecipHyp.lean`, each rounded once and fitted into the exponent range.

**Special values** for `z = a + bi`; "finite" means finite and not `0`, and for a zero part the table gives the number with its
sign.

| `a` | `b` | `sech z` | `csch z` | `coth z` |
|---|---|---|---|---|
| `±0` | `±0` | `1 ± 0i`, `−ab` | `±∞ + NaN i`, `a` | `±∞ + NaN i`, `a` |
| finite | `±0` | `sech a ± 0i`, `−ab` | `csch a ± 0i`, `−b` | `coth a ± 0i`, `−b` |
| `±0` | finite | `sec b ± 0i`, `−a sin b` | `±0 − csc b i`, `a cos b` | `±0 − cot b i`, `a` |
| `±∞` | any | `±0 ± 0i`, `cos b` and `−a sin b` | `±0 ± 0i`, `a cos b` and `−sin b` | `±1 ± 0i`, `a` and `−sin b cos b` |
| `NaN` | `±0` | `NaN ± 0i`, `−b` | `NaN ± 0i`, `−b` | `NaN ± 0i`, `−b` |
| `±0` | `±∞`, `NaN` | `NaN ± 0i`, `−a sin b` | `±0 + NaN i`, `a` | `±0 + NaN i`, `a` |
| finite | `±∞`, `NaN` | `NaN + NaN i` | `NaN + NaN i` | `NaN + NaN i` |
| `NaN` | not `0` | `NaN + NaN i` | `NaN + NaN i` | `NaN + NaN i` |

The rules are those of `AzComplexFloat/RecipTrig.lean`: `csch` and `coth` have the value of `1/(±0 ± 0i)` at their pole; for an
infinite `a` the values do not depend on `b`; a part whose numerator has a zero factor (`sinh 0`, `sin 0`) is `0`, even if the other
number is infinite or `NaN`; and a zero part has the sign of its numerator, where an undefined factor counts as positive, except
that `sin (−∞)` counts as negative.

**Huge real parts.**  The parts of `sech` and `csch`, and the imaginary part of `coth`, are extremely small for a large `|a|`.  For
`|a| > 2^41` they are first computed at `±2^41` (`fitDecay`).

`sechGaussianRatPrecRound`, `cschGaussianRatPrecRound` and `cothGaussianRatPrecRound` are the same for a Gaussian rational; exact zeros
are `+0`, and `csch 0 = coth 0 = ∞ + NaN i`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (cotRulePart cotRatPart negRounded)

/-- The real part of `coth (a + ib)`, fitted. -/
def cothReFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (cotRulePart true b.big a.big p mode) p mode a.signBit

/-- The imaginary part of `coth (a + ib)`, fitted. -/
def cothImFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  let f := fun x => negRounded (cotRulePart false b.big x p (-mode))
  if a.big.isNormal && b.big.isNormal then fitDecay f a.big p mode
  else AzFloat.fitRange (f a.big) p mode (!tanhImZeroSign b)

/-- `sech z`, each part rounded once (`NaN` for a zero precision). -/
def sechPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipPartFit false false false z.im z.re pRe mRe) (recipPartFit false true true z.im z.re pIm mIm)

/-- `csch z`, each part rounded once (`NaN` for a zero precision). -/
def cschPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.re.isZero && z.im.isZero then pair (.infinity z.re.signBit, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipPartFit true true false z.im z.re pRe mRe) (recipPartFit true false true z.im z.re pIm mIm)

/-- `coth z`, each part rounded once (`NaN` for a zero precision). -/
def cothPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.re.isZero && z.im.isZero then pair (.infinity z.re.signBit, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cothReFit z.re z.im pRe mRe) (cothImFit z.re z.im pIm mIm)

/-- `sech z` at the larger precision of the parts, to nearest. -/
def sech (z : AzComplexFloat) : AzComplexFloat :=
  (sechPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `csch z` at the larger precision of the parts, to nearest. -/
def csch (z : AzComplexFloat) : AzComplexFloat :=
  (cschPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `coth z` at the larger precision of the parts, to nearest. -/
def coth (z : AzComplexFloat) : AzComplexFloat :=
  (cothPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-! ### Gaussian rationals -/

/-- The imaginary part of `coth (a + ib)` for rational `a` and `b`, fitted. -/
def cothRatImFit (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  let f := fun x => negRounded (cotRatPart false b x p (-mode))
  if b.num = 0 ∨ a.num = 0 then AzFloat.fitRange (f a) p mode true else fitDecayRat f a p mode

/-- `sech w`, each part rounded once (`NaN` for a zero precision). -/
def sechGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPartFit false false false w.im w.re pRe mRe) (recipRatPartFit false true true w.im w.re pIm mIm)

/-- `csch w`, each part rounded once (`NaN` for a zero precision). -/
def cschGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w.im.num = 0 ∧ w.re.num = 0 then pair (.infinity true, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPartFit true true false w.im w.re pRe mRe) (recipRatPartFit true false true w.im w.re pIm mIm)

/-- `coth w`, each part rounded once (`NaN` for a zero precision). -/
def cothGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w.im.num = 0 ∧ w.re.num = 0 then pair (.infinity true, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (cotRatPart true w.im w.re pRe mRe) pRe mRe true) (cothRatImFit w.re w.im pIm mIm)

end Azurite.AzComplexFloat
