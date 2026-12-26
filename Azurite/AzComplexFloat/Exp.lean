/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Arith
public import Azurite.AzFloat.FitFar
public import Azurite.AzFloat.Elementary
public import Azurite.AzComplexBigExpFloat.Exp
public import Azurite.AzComplexBigExpFloat.ExpGaussianRat

@[expose] public section

/-!
# `e^z` and `e^z − 1` on `AzComplexFloat`

`expPrecRound` and `expM1PrecRound` round each part once, with Malachite's special values (those of
`cexp` in Annex G of the C99 standard):

* `f(a ± 0i) = e^a ± 0i` (or `e^a − 1 ± 0i`), even if `a` is `NaN`;
* `f(−∞ + bi)` is `±0 ± 0i` (or `−1 ± 0i`) for a finite `b ≠ 0`, with the signs of `cos b` and
  `sin b`, and `0 + 0i` (or `−1 + 0i`) if `b` is `NaN` or infinite;
* `f(∞ + bi) = ±∞ ± ∞i` with the same signs for a finite `b ≠ 0`, and `∞ + NaN i` for the others;
* `NaN` in both parts in all other cases where `a` or `b` is `NaN` or `b` is infinite.

**Huge real parts.**  For `|a| > 2^41` the parts are first computed at `±2^41`.  When that result is far
out of the exponent range, so is the one at `a`, on the same side and with the same sign, and it is
not computed (`fitFar`).  Otherwise, which would need `cos b` or `sin b` to be about as small as
`e^(−2^41)`, the exact argument is used.

`expGaussianRatPrecRound` and `expM1GaussianRatPrecRound` are the same for a Gaussian rational.
-/

namespace Azurite.AzComplexFloat

/-- `2^41`. -/
def expClamp : AzBigExpFloat := .powerOf2 (AzInt.ofInt 41)

theorem isFinite_expClamp : expClamp.isFinite = true := by decide +kernel

theorem isFinite_neg_expClamp : (-expClamp).isFinite = true := by decide +kernel

/-- The fitted `f a`, for an `f` such as `a ↦ e^a cos b`; if `a` is beyond `±2^41`, `f` is first tried
there.  `under`: does `f` tend to `0` at `−∞`? -/
def fitExp (under : Bool) (f : (a : AzBigExpFloat) → a.isFinite = true → AzBigExpFloat × Ordering)
    (a : AzBigExpFloat) (ha : a.isFinite = true) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  if AzBigExpFloat.lt expClamp a then
    AzFloat.fitFar AzFloat.farOver (f expClamp isFinite_expClamp) (fun _ => f a ha) p mode
  else if under && AzBigExpFloat.lt a (-expClamp) then
    AzFloat.fitFar AzFloat.farUnder (f (-expClamp) isFinite_neg_expClamp) (fun _ => f a ha) p mode
  else AzFloat.fitRange (f a ha) p mode true

/-- The signs of the zeros of `e^(−∞ + ib)`: those of `cos b` and `sin b` for a finite `b ≠ 0`. -/
def expBotSigns (b : AzBigExpFloat) : Bool × Bool :=
  if b.isNormal then ((AzBigExpFloat.cosPrecRound b 1 .Nearest).1.isPositive,
    (AzBigExpFloat.sinPrecRound b 1 .Nearest).1.isPositive)
  else (true, true)

/-- The signs of the exact zeros of `e^z`. -/
def expSigns (z : AzComplexFloat) : Bool × Bool :=
  if z.im.isZero then (true, z.im.signBit)
  else if z.re.big = .infinity false then expBotSigns z.im.big
  else (true, true)

/-- `e^z`, each part rounded once (`NaN` for a zero precision). -/
def expPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if hz : z.re.big.isFinite = true ∧ z.im.big.isNormal = true then
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (fitExp true (fun a ha => AzBigExpFloat.expRePrecRound a z.im.big ha hz.2 pRe mRe)
        z.re.big hz.1 pRe mRe)
      (fitExp true (fun a ha => AzBigExpFloat.expImPrecRound a z.im.big ha hz.2 pIm mIm)
        z.re.big hz.1 pIm mIm)
  else fitC (z.toBig.expPrecRound pRe pIm mRe mIm) pRe pIm mRe mIm (expSigns z).1 (expSigns z).2

/-- `e^z − 1`, each part rounded once (`NaN` for a zero precision). -/
def expM1PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if hz : z.re.big.isFinite = true ∧ z.im.big.isNormal = true then
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (fitExp false (fun a ha => AzBigExpFloat.expM1RePrecRound a z.im.big ha hz.2 pRe mRe)
        z.re.big hz.1 pRe mRe)
      (fitExp true (fun a ha => AzBigExpFloat.expImPrecRound a z.im.big ha hz.2 pIm mIm)
        z.re.big hz.1 pIm mIm)
  else fitC (z.toBig.expM1PrecRound pRe pIm mRe mIm) pRe pIm mRe mIm (!z.re.negZero) (expSigns z).2

/-- `e^z` at the larger precision of the parts, to nearest. -/
def exp (z : AzComplexFloat) : AzComplexFloat :=
  (expPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `e^z − 1` at the larger precision of the parts, to nearest. -/
def expM1 (z : AzComplexFloat) : AzComplexFloat :=
  (expM1PrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-! ### Gaussian rationals -/

/-- `2^41` as a rational. -/
def expClampRat : AzRat := (AzInt.ofInt (2 ^ 41)).toAzRat

/-- `fitExp` for a rational argument. -/
def fitExpRat (under : Bool) (f : AzRat → AzBigExpFloat × Ordering) (a : AzRat) (p : Nat)
    (mode : RoundingMode) : AzFloat × Ordering :=
  if expClampRat < a then
    AzFloat.fitFar AzFloat.farOver (f expClampRat) (fun _ => f a) p mode
  else if under && decide (a < -expClampRat) then
    AzFloat.fitFar AzFloat.farUnder (f (-expClampRat)) (fun _ => f a) p mode
  else AzFloat.fitRange (f a) p mode true

/-- `e^w`, each part rounded once (`NaN` for a zero precision). -/
def expGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hb : w.im.num = 0 then
      pair (fitExpRat true (fun a => AzBigExpFloat.expRatPrecRound a pRe mRe) w.re pRe mRe)
        (.posZero, .eq)
    else pair
      (fitExpRat true (fun a => AzBigExpFloat.expReRatPrecRound a w.im hb pRe mRe) w.re pRe mRe)
      (fitExpRat true (fun a => AzBigExpFloat.expImRatPrecRound a w.im hb pIm mIm) w.re pIm mIm)

/-- `e^w − 1`, each part rounded once (`NaN` for a zero precision). -/
def expM1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if hb : w.im.num = 0 then
      pair (fitExpRat false (fun a => AzBigExpFloat.expM1RatPrecRound a pRe mRe) w.re pRe mRe)
        (.posZero, .eq)
    else pair
      (fitExpRat false (fun a => AzBigExpFloat.expM1ReRatPrecRound a w.im hb pRe mRe) w.re pRe mRe)
      (fitExpRat true (fun a => AzBigExpFloat.expImRatPrecRound a w.im hb pIm mIm) w.re pIm mIm)

end Azurite.AzComplexFloat
