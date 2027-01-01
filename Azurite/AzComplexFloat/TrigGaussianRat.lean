/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Exp
public import Azurite.AzComplexBigExpFloat.TrigGaussianRat

@[expose] public section

/-!
# The trigonometric and hyperbolic functions of a Gaussian rational, as an `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/TrigGaussianRat.lean`, each rounded once and fitted into the exponent range.  A
rational zero has no sign, and a part that is exactly `0` is `+0`, as for the exponential.

If the argument of the hyperbolic functions is beyond `±2^41`, a part that overflows or underflows is first computed at `±2^41`,
as for floats (`fitHypRat`, `fitDecayRat`).
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (sinCosRatPart tanhRatRe tanhRatIm negRounded)

/-- The fitted `f b`, for an `f` with a magnitude that grows with `|b|`; if `b` is beyond `±2^41`, `f` is first tried there. -/
def fitHypRat (f : AzRat → AzBigExpFloat × Ordering) (b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if expClampRat < b then AzFloat.fitFar AzFloat.farOver (f expClampRat) (fun _ => f b) p mode
  else if b < -expClampRat then AzFloat.fitFar AzFloat.farOver (f (-expClampRat)) (fun _ => f b) p mode
  else AzFloat.fitRange (f b) p mode true

/-- The fitted `f a`, for an `f` with a magnitude that falls with `|a|`; if `a` is beyond `±2^41`, `f` is first tried there. -/
def fitDecayRat (f : AzRat → AzBigExpFloat × Ordering) (a : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if expClampRat < a then AzFloat.fitFar AzFloat.farUnder (f expClampRat) (fun _ => f a) p mode
  else if a < -expClampRat then AzFloat.fitFar AzFloat.farUnder (f (-expClampRat)) (fun _ => f a) p mode
  else AzFloat.fitRange (f a) p mode true

/-- The product `f(a) h(b)`, or its negative for `ng`, fitted. -/
def sinCosRatPartFit (sn sh ng : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  let f := fun y => if ng then negRounded (sinCosRatPart sn sh a y p (-mode)) else sinCosRatPart sn sh a y p mode
  if b.num = 0 ∨ (sn = true ∧ a.num = 0) then AzFloat.fitRange (f b) p mode true else fitHypRat f b p mode

/-- The imaginary part of `tanh (a + ib)`, fitted. -/
def tanhRatImFit (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  if a.num = 0 ∨ b.num = 0 then AzFloat.fitRange (tanhRatIm a b p mode) p mode true
  else fitDecayRat (fun x => tanhRatIm x b p mode) a p mode

/-- `sin w`, each part rounded once (`NaN` for a zero precision). -/
def sinGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPartFit true false false w.re w.im pRe mRe) (sinCosRatPartFit false true false w.re w.im pIm mIm)

/-- `cos w`, each part rounded once (`NaN` for a zero precision). -/
def cosGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPartFit false false false w.re w.im pRe mRe) (sinCosRatPartFit true true true w.re w.im pIm mIm)

/-- `sin w` and `cos w`, each as its own function gives it. -/
def sinCosGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinGaussianRatPrecRound w pRe pIm mRe mIm, cosGaussianRatPrecRound w pRe pIm mRe mIm)

/-- `sinh w`, each part rounded once (`NaN` for a zero precision). -/
def sinhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPartFit false true false w.im w.re pRe mRe) (sinCosRatPartFit true false false w.im w.re pIm mIm)

/-- `cosh w`, each part rounded once (`NaN` for a zero precision). -/
def coshGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPartFit false false false w.im w.re pRe mRe) (sinCosRatPartFit true true false w.im w.re pIm mIm)

/-- `sinh w` and `cosh w`, each as its own function gives it. -/
def sinhCoshGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinhGaussianRatPrecRound w pRe pIm mRe mIm, coshGaussianRatPrecRound w pRe pIm mRe mIm)

/-- `tan w`, each part rounded once (`NaN` for a zero precision). -/
def tanGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhRatImFit w.im w.re pRe mRe) (AzFloat.fitRange (tanhRatRe w.im w.re pIm mIm) pIm mIm true)

/-- `tanh w`, each part rounded once (`NaN` for a zero precision). -/
def tanhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (tanhRatRe w.re w.im pRe mRe) pRe mRe true) (tanhRatImFit w.re w.im pIm mIm)

end Azurite.AzComplexFloat
