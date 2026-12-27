/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.SinCos
public import Azurite.AzComplexBigExpFloat.Tan

@[expose] public section

/-!
# `tan z` and `tanh z` on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/Tan.lean`, each rounded once and fitted into the exponent range, with Malachite's
special values; `tan (a + ib) = y + ix` where `x + iy = tanh (b + ia)`.

**Signs of zeros.**  The real part of `tanh (a + ib)` is `0` only for `a = ±0`, and has the sign of `a`.  The imaginary part is
`0` for `b = ±0`, with the sign of `b`, and for `a = ±∞`, with the sign of `sin b cos b`; an undefined factor counts as
positive, except that `sin (−∞)` counts as negative (`tanhImZeroSign`).

**Huge real parts.**  The imaginary part of `tanh (a + ib)` is about `2 sin 2b e^(−2|a|)`.  For `|a| > 2^41` it is first
computed at `±2^41`.  That result is far below the exponent range, and so is the one at `a`, on the same side, which is not
computed (`fitDecay`).
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (tanhRe tanhIm)

/-- The fitted `f a`, for an `f` with a magnitude that falls with `|a|`; if `a` is beyond `±2^41`, `f` is first tried there. -/
def fitDecay (f : AzBigExpFloat → AzBigExpFloat × Ordering) (a : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  if AzBigExpFloat.lt expClamp a then AzFloat.fitFar AzFloat.farUnder (f expClamp) (fun _ => f a) p mode
  else if AzBigExpFloat.lt a (-expClamp) then
    AzFloat.fitFar AzFloat.farUnder (f (-expClamp)) (fun _ => f a) p mode
  else AzFloat.fitRange (f a) p mode true

/-- The sign of an imaginary part of `tanh (a + ib)` that is an exact zero: that of `sin b cos b`. -/
def tanhImZeroSign (b : AzFloat) : Bool := sinCosSign true b == sinCosSign false b

/-- The real part of `tanh (a + ib)`, fitted. -/
def tanhReFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (tanhRe a.big b.big p mode) p mode a.signBit

/-- The imaginary part of `tanh (a + ib)`, fitted. -/
def tanhImFit (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  if a.big.isNormal && b.big.isNormal then fitDecay (fun x => tanhIm x b.big p mode) a.big p mode
  else AzFloat.fitRange (tanhIm a.big b.big p mode) p mode (tanhImZeroSign b)

/-- `tanh z`, each part rounded once (`NaN` for a zero precision). -/
def tanhPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhReFit z.re z.im pRe mRe) (tanhImFit z.re z.im pIm mIm)

/-- `tan z`, each part rounded once (`NaN` for a zero precision). -/
def tanPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhImFit z.im z.re pRe mRe) (tanhReFit z.im z.re pIm mIm)

/-- `tanh z` at the larger precision of the parts, to nearest. -/
def tanh (z : AzComplexFloat) : AzComplexFloat :=
  (tanhPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `tan z` at the larger precision of the parts, to nearest. -/
def tan (z : AzComplexFloat) : AzComplexFloat :=
  (tanPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

end Azurite.AzComplexFloat
