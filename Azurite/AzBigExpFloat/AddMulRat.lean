/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Add
public import Azurite.AzBigExpFloat.AddSubRat
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzBigExpFloat.Float64Emulate
public import Azurite.AzBigExpFloat.Shift
public import Azurite.AzRat.Mul
public import Azurite.AzBigExpFloat.Float32Emulate

@[expose] public section

/-!
# Fused multiply-add and multiply-subtract with a rational factor

`addMulRatPrecRound x y z p mode` is `x + y·z` with a single rounding for floats `x`, `y` and a
rational `z`, and `subMulRatPrecRound` is `x − y·z`.  A finite `y = ±m · 2^k` (`m` its integer
significand) is kept apart from its exponent: `x ± y·z = (x · 2^(−k) ± (±m)·z) · 2^k`, so the
one rounding is the float-plus-rational addition `addRatPrecRound` (or `subRatPrecRound`) of
the shifted `x` and the small rational `±m·z`, and the result is shifted back — both shifts
are exact and cost nothing.  (Converting `y` itself to a rational would build a numerator or
denominator of `|k|` bits, and every later step would pay for it.)  An infinite `y`
gives `±∞` (or `NaN` when `z = 0`), added with `addPrecRound`.  `fusedMulRat` is the common
shape, parameterized by the float–float and float–rational operations.

`addMulRatFloat64`/`subMulRatFloat64` are the correctly rounded `Float` versions.
-/

namespace Azurite.AzBigExpFloat

/-- `x ⊕ y·z` for a rational `z`, with the float–float operation `opF` and the float–rational
operation `opR` doing the single rounding: for a finite `y = ±m · 2^k` it is applied to
`x · 2^(−k)` and the exact rational `±m·z`, and the result is shifted by `k`; an infinite `y`
gives an infinity of the product's sign (`NaN` when `z = 0`). -/
def fusedMulRat (opF : AzBigExpFloat → AzBigExpFloat → Nat → RoundingMode → AzBigExpFloat × Ordering)
    (opR : AzBigExpFloat → AzRat → Nat → RoundingMode → AzBigExpFloat × Ordering)
    (x y : AzBigExpFloat) (z : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match y with
  | nan => (nan, .eq)
  | infinity s => if z.num = 0 then (nan, .eq) else opF x (infinity (s == z.sign)) p mode
  | zero => opR x 0 p mode
  | finite s e _ m _ =>
    let k := e - (AzNat.ofNat m.size).toAzInt
    let r := opR (shiftLeft x (-k)) ((AzInt.mkNorm s m).toAzRat * z) p mode
    (shiftLeft r.1 k, r.2)

/-- `x + y·z` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def addMulRatPrecRound (x y : AzBigExpFloat) (z : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  fusedMulRat addPrecRound addRatPrecRound x y z p mode

/-- `x − y·z` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def subMulRatPrecRound (x y : AzBigExpFloat) (z : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  fusedMulRat subPrecRound subRatPrecRound x y z p mode

/-- `x + y·z` rounded to nearest at the larger of the floats' precisions. -/
def addMulRat (x y : AzBigExpFloat) (z : AzRat) : AzBigExpFloat :=
  (addMulRatPrecRound x y z (combinedPrecision x y) .Nearest).1

/-- `x − y·z` rounded to nearest at the larger of the floats' precisions. -/
def subMulRat (x y : AzBigExpFloat) (z : AzRat) : AzBigExpFloat :=
  (subMulRatPrecRound x y z (combinedPrecision x y) .Nearest).1

/-- The correctly rounded `x + y·z` for `Float`s `x`, `y` and a rational `z`; an exact zero is `−0`
only when `x` and `y·z` are both `−0` (a zero `z` counts as positive) (Malachite's zero-sign rule).
-/
def addMulRatFloat64 (x y : Float) (z : AzRat) : Float :=
  emulateFinishZ (isNegZero64 x && (isZero64 y || z.num == 0) && (signNeg64 y != !z.sign))
    (addMulRatPrecRound (ofFloat64 x) (ofFloat64 y) z 53 .Nearest)

/-- The correctly rounded `x − y·z` for `Float`s `x`, `y` and a rational `z`; an exact zero is `−0`
only when `x` and `−y·z` are both `−0` (a zero `z` counts as positive) (Malachite's zero-sign rule).
-/
def subMulRatFloat64 (x y : Float) (z : AzRat) : Float :=
  emulateFinishZ (isNegZero64 x && (isZero64 y || z.num == 0) && (signNeg64 y == !z.sign))
    (subMulRatPrecRound (ofFloat64 x) (ofFloat64 y) z 53 .Nearest)

/-- The correctly rounded `x + y·z` for `Float32`s `x`, `y` and a rational `z`; an exact zero is
`−0` only when `x` and `y·z` are both `−0` (a zero `z` counts as positive) (Malachite's zero-sign
rule). -/
def addMulRatFloat32 (x y : Float32) (z : AzRat) : Float32 :=
  emulateFinishZ32 (isNegZero32 x && (isZero32 y || z.num == 0) && (signNeg32 y != !z.sign))
    (addMulRatPrecRound (ofFloat32 x) (ofFloat32 y) z 24 .Nearest)

/-- The correctly rounded `x − y·z` for `Float32`s `x`, `y` and a rational `z`; an exact zero is
`−0` only when `x` and `−y·z` are both `−0` (a zero `z` counts as positive) (Malachite's zero-sign
rule). -/
def subMulRatFloat32 (x y : Float32) (z : AzRat) : Float32 :=
  emulateFinishZ32 (isNegZero32 x && (isZero32 y || z.num == 0) && (signNeg32 y == !z.sign))
    (subMulRatPrecRound (ofFloat32 x) (ofFloat32 y) z 24 .Nearest)

end Azurite.AzBigExpFloat
