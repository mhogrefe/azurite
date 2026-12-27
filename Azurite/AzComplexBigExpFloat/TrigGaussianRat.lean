/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TrigRatParts
public import Azurite.AzComplexBigExpFloat.SinCos
public import Azurite.AzBigExpFloat.SinRat
public import Azurite.AzBigExpFloat.CosRat
public import Azurite.AzBigExpFloat.TanRat
public import Azurite.AzBigExpFloat.SinhRat
public import Azurite.AzBigExpFloat.CoshRat
public import Azurite.AzBigExpFloat.TanhRat

@[expose] public section

/-!
# The trigonometric and hyperbolic functions of a Gaussian rational

`sinGaussianRatPrecRound`, `cosGaussianRatPrecRound`, `tanGaussianRatPrecRound`, `sinhGaussianRatPrecRound`,
`coshGaussianRatPrecRound` and `tanhGaussianRatPrecRound` round each part once, with the comparisons with the exact values; the
argument is not rounded first.  `sinCosGaussianRatPrecRound` and `sinhCoshGaussianRatPrecRound` return two results.  The formulas
are those of `SinCos.lean`, `SinhCosh.lean` and `Tan.lean`.  A part is a real function if the real or the imaginary part of `w`
is `0`, and one of the parts of `TrigRatParts.lean` otherwise.

`Equiv/TrigGaussianRat.lean` proves the results correctly rounded.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- `f(a) h(b)`, `f` the sine (`sn`) or the cosine, `h` the hyperbolic sine (`sh`) or cosine, for rational `a` and `b`. -/
def sinCosRatPart (sn sh : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (sn = true ∧ a.num = 0) ∨ (sh = true ∧ b.num = 0) then (.zero, .eq)
  else if hb : b.num = 0 then
    if sn then AzBigExpFloat.sinRatPrecRound a p mode else AzBigExpFloat.cosRatPrecRound a p mode
  else if ha : a.num = 0 then
    if sh then AzBigExpFloat.sinhRatPrecRound b p mode else AzBigExpFloat.coshRatPrecRound b p mode
  else trigHypRatPart sn sh a b ha hb p mode

/-- The real part of `tanh (a + ib)` for rational `a` and `b`. -/
def tanhRatRe (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : a.num = 0 ∨ b.num = 0 then AzBigExpFloat.tanhRatPrecRound a p mode
  else tanhRatPartRound false a b (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h')) p mode

/-- The imaginary part of `tanh (a + ib)` for rational `a` and `b`. -/
def tanhRatIm (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hb : b.num = 0 then (.zero, .eq)
  else if ha : a.num = 0 then AzBigExpFloat.tanRatPrecRound b p mode
  else tanhRatPartRound true a b ha hb p mode

/-- `sin w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def sinGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPart true false w.re w.im pRe mRe) (sinCosRatPart false true w.re w.im pIm mIm)

/-- `cos w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def cosGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPart false false w.re w.im pRe mRe) (negRounded (sinCosRatPart true true w.re w.im pIm (-mIm)))

/-- `sin w` and `cos w`, each as its own function gives it. -/
def sinCosGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinGaussianRatPrecRound w pRe pIm mRe mIm, cosGaussianRatPrecRound w pRe pIm mRe mIm)

/-- `sinh w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def sinhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPart false true w.im w.re pRe mRe) (sinCosRatPart true false w.im w.re pIm mIm)

/-- `cosh w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def coshGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (sinCosRatPart false false w.im w.re pRe mRe) (sinCosRatPart true true w.im w.re pIm mIm)

/-- `sinh w` and `cosh w`, each as its own function gives it. -/
def sinhCoshGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded × Rounded :=
  (sinhGaussianRatPrecRound w pRe pIm mRe mIm, coshGaussianRatPrecRound w pRe pIm mRe mIm)

/-- `tan w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def tanGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhRatIm w.im w.re pRe mRe) (tanhRatRe w.im w.re pIm mIm)

/-- `tanh w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def tanhGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (tanhRatRe w.re w.im pRe mRe) (tanhRatIm w.re w.im pIm mIm)

end Azurite.AzComplexBigExpFloat
