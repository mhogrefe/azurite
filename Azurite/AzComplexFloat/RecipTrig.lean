/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Tan
public import Azurite.AzComplexFloat.TrigGaussianRat
public import Azurite.AzComplexBigExpFloat.RecipTrigGaussianRat

@[expose] public section

/-!
# `sec z`, `csc z` and `cot z` on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/RecipTrig.lean`, each rounded once and fitted into the exponent range.

**Special values** for `z = a + bi`; "finite" means finite and not `0`, and for a zero part the table gives the number with its
sign.

| `a` | `b` | `sec z` | `csc z` | `cot z` |
|---|---|---|---|---|
| `±0` | `±0` | `1 ± 0i`, `ab` | `±∞ + NaN i`, `a` | `±∞ + NaN i`, `a` |
| `±0` | finite | `sech b ± 0i`, `ab` | `±0 − csch b i`, `a` | `±0 − coth b i`, `a` |
| finite | `±0` | `sec a ± 0i`, `b sin a` | `csc a ± 0i`, `−b cos a` | `cot a ± 0i`, `−b` |
| any | `±∞` | `±0 ± 0i`, `cos a` and `b sin a` | `±0 ± 0i`, `sin a` and `−b cos a` | `±0 ± i`, `sin a cos a` and `−b` |
| `±0` | `NaN` | `NaN ± 0i`, `a` | `±0 + NaN i`, `a` | `±0 + NaN i`, `a` |
| `±∞`, `NaN` | `±0` | `NaN ± 0i`, `b sin a` | `NaN ± 0i`, `−b` | `NaN ± 0i`, `−b` |
| finite | `NaN` | `NaN + NaN i` | `NaN + NaN i` | `NaN + NaN i` |
| `±∞`, `NaN` | finite, `NaN` | `NaN + NaN i` | `NaN + NaN i` | `NaN + NaN i` |

* **The pole.**  `csc` and `cot` are infinite at `0` from every direction, but with different arguments, so they have the value of
  `1/(±0 ± 0i)`.
* **`b = ±∞`.**  `|sec z|` and `|csc z|` are at most `1/sinh |b|`, so the values do not depend on `a`, even if it is infinite or `NaN`.
* **Known zeros are kept**, as for the sine and the cosine: a part whose numerator has a zero factor is `0`, even if the other number
  is infinite or `NaN`.  (`1` divided by the special value of `cos (NaN + 0i)` would be `NaN + NaN i`.)
* **Signs of zeros.**  A zero part has the sign of its numerator, the product of the signs of the factors, where an undefined factor
  counts as positive, except that `sin (−∞)` counts as negative (`recipZeroSign`; `tanhImZeroSign` for `sin a cos a`).

**Huge imaginary parts.**  The parts of `sec` and `csc`, and the real part of `cot`, are extremely small for a large `|b|`.  For
`|b| > 2^41` they are first computed at `±2^41` (`fitDecay`).

`secGaussianRatPrecRound`, `cscGaussianRatPrecRound` and `cotGaussianRatPrecRound` are the same for a Gaussian rational; exact zeros
are `+0`, and `csc 0 = cot 0 = ∞ + NaN i`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (recipRulePart cotRulePart recipRatPart cotRatPart negRounded)

/-- The sign of a part of `sec` or `csc` that is an exact zero, negated for `ng`. -/
def recipZeroSign (cs im ng : Bool) (a b : AzFloat) : Bool := (sinCosSign (cs != im) a == hypSign im b) != ng

/-- A part of `sec` or `csc`, or its negative for `ng`, fitted. -/
def recipPartFit (cs im ng : Bool) (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  let f := fun y => if ng then negRounded (recipRulePart cs im a.big y p (-mode)) else recipRulePart cs im a.big y p mode
  if a.big.isNormal && b.big.isNormal then fitDecay f b.big p mode
  else AzFloat.fitRange (f b.big) p mode (recipZeroSign cs im ng a b)

/-- The real part of `cot (a + ib)`, fitted. -/
def cotReFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  if a.big.isNormal && b.big.isNormal then fitDecay (fun y => cotRulePart false a.big y p mode) b.big p mode
  else AzFloat.fitRange (cotRulePart false a.big b.big p mode) p mode (tanhImZeroSign a)

/-- The imaginary part of `cot (a + ib)`, fitted. -/
def cotImFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (negRounded (cotRulePart true a.big b.big p (-mode))) p mode (!b.signBit)

/-- `sec z`, each part rounded once (`NaN` for a zero precision). -/
def secPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipPartFit false false false z.re z.im pRe mRe) (recipPartFit false true false z.re z.im pIm mIm)

/-- `csc z`, each part rounded once (`NaN` for a zero precision). -/
def cscPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.re.isZero && z.im.isZero then pair (.infinity z.re.signBit, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipPartFit true false false z.re z.im pRe mRe) (recipPartFit true true true z.re z.im pIm mIm)

/-- `cot z`, each part rounded once (`NaN` for a zero precision). -/
def cotPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.re.isZero && z.im.isZero then pair (.infinity z.re.signBit, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cotReFit z.re z.im pRe mRe) (cotImFit z.re z.im pIm mIm)

/-- `sec z` at the larger precision of the parts, to nearest. -/
def sec (z : AzComplexFloat) : AzComplexFloat :=
  (secPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `csc z` at the larger precision of the parts, to nearest. -/
def csc (z : AzComplexFloat) : AzComplexFloat :=
  (cscPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `cot z` at the larger precision of the parts, to nearest. -/
def cot (z : AzComplexFloat) : AzComplexFloat :=
  (cotPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-! ### Gaussian rationals -/

/-- A part of `sec` or `csc`, or its negative for `ng`, for rational `a` and `b`, fitted. -/
def recipRatPartFit (cs im ng : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  let f := fun y => if ng then negRounded (recipRatPart cs im a y p (-mode)) else recipRatPart cs im a y p mode
  if a.num = 0 ∨ b.num = 0 then AzFloat.fitRange (f b) p mode true else fitDecayRat f b p mode

/-- The real part of `cot (a + ib)` for rational `a` and `b`, fitted. -/
def cotRatReFit (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  if a.num = 0 ∨ b.num = 0 then AzFloat.fitRange (cotRatPart false a b p mode) p mode true
  else fitDecayRat (fun y => cotRatPart false a y p mode) b p mode

/-- `sec w`, each part rounded once (`NaN` for a zero precision). -/
def secGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPartFit false false false w.re w.im pRe mRe) (recipRatPartFit false true false w.re w.im pIm mIm)

/-- `csc w`, each part rounded once (`NaN` for a zero precision). -/
def cscGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w.re.num = 0 ∧ w.im.num = 0 then pair (.infinity true, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (recipRatPartFit true false false w.re w.im pRe mRe) (recipRatPartFit true true true w.re w.im pIm mIm)

/-- `cot w`, each part rounded once (`NaN` for a zero precision). -/
def cotGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w.re.num = 0 ∧ w.im.num = 0 then pair (.infinity true, .eq) (.nan, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (cotRatReFit w.re w.im pRe mRe) (AzFloat.fitRange (negRounded (cotRatPart true w.re w.im pIm (-mIm))) pIm mIm true)

end Azurite.AzComplexFloat
