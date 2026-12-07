/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.AddMul
public import Azurite.AzBigExpFloat.AddMulRat
public import Azurite.AzBigExpFloat.Float32Emulate

@[expose] public section

/-!
# A product plus or minus a product with a rational factor

`mulAddMulRatPrecRound x y z w p mode` is `x·y + z·w` with a single rounding for floats `x`,
`y`, `z` and a rational `w`, and `mulSubMulRatPrecRound` is `x·y − z·w`: the product `x·y` is
formed exactly (`exactMul`) and the fused `addMulRatPrecRound`/`subMulRatPrecRound` of
`AddMulRat` adds `z·w` with the one rounding.  Special values follow `Spec.mul` then `Spec.add`.

`mulAddMulRatFloat64`/`mulSubMulRatFloat64` are the correctly rounded `Float` versions.
-/

namespace Azurite.AzBigExpFloat

/-- `x·y + z·w` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def mulAddMulRatPrecRound (x y z : AzBigExpFloat) (w : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  addMulRatPrecRound (exactMul x y) z w p mode

/-- `x·y − z·w` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def mulSubMulRatPrecRound (x y z : AzBigExpFloat) (w : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  subMulRatPrecRound (exactMul x y) z w p mode

/-- `x·y + z·w` rounded to nearest at the largest of the floats' precisions. -/
def mulAddMulRat (x y z : AzBigExpFloat) (w : AzRat) : AzBigExpFloat :=
  (mulAddMulRatPrecRound x y z w (fusedPrecision x y z) .Nearest).1

/-- `x·y − z·w` rounded to nearest at the largest of the floats' precisions. -/
def mulSubMulRat (x y z : AzBigExpFloat) (w : AzRat) : AzBigExpFloat :=
  (mulSubMulRatPrecRound x y z w (fusedPrecision x y z) .Nearest).1

/-- The correctly rounded `x·y + z·w` for `Float`s `x`, `y`, `z` and a rational `w`; an exact zero
is `−0` only when `x·y` and `z·w` are both `−0` (a zero `w` counts as positive) (Malachite's
zero-sign rule). -/
def mulAddMulRatFloat64 (x y z : Float) (w : AzRat) : Float :=
  emulateFinishZ ((isZero64 x || isZero64 y) && (signNeg64 x != signNeg64 y) &&
    (isZero64 z || w.num == 0) &&
    (signNeg64 z != !w.sign))
    (mulAddMulRatPrecRound (ofFloat64 x) (ofFloat64 y) (ofFloat64 z) w 53 .Nearest)

/-- The correctly rounded `x·y − z·w` for `Float`s `x`, `y`, `z` and a rational `w`; an exact zero
is `−0` only when `x·y` and `−z·w` are both `−0` (a zero `w` counts as positive) (Malachite's
zero-sign rule). -/
def mulSubMulRatFloat64 (x y z : Float) (w : AzRat) : Float :=
  emulateFinishZ ((isZero64 x || isZero64 y) && (signNeg64 x != signNeg64 y) &&
    (isZero64 z || w.num == 0) &&
    (signNeg64 z == !w.sign))
    (mulSubMulRatPrecRound (ofFloat64 x) (ofFloat64 y) (ofFloat64 z) w 53 .Nearest)

/-- The correctly rounded `x·y + z·w` for `Float32`s `x`, `y`, `z` and a rational `w`; an exact zero
is `−0` only when `x·y` and `z·w` are both `−0` (a zero `w` counts as positive) (Malachite's
zero-sign rule). -/
def mulAddMulRatFloat32 (x y z : Float32) (w : AzRat) : Float32 :=
  emulateFinishZ32 ((isZero32 x || isZero32 y) && (signNeg32 x != signNeg32 y) &&
    (isZero32 z || w.num == 0) &&
    (signNeg32 z != !w.sign))
    (mulAddMulRatPrecRound (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) w 24 .Nearest)

/-- The correctly rounded `x·y − z·w` for `Float32`s `x`, `y`, `z` and a rational `w`; an exact zero
is `−0` only when `x·y` and `−z·w` are both `−0` (a zero `w` counts as positive) (Malachite's
zero-sign rule). -/
def mulSubMulRatFloat32 (x y z : Float32) (w : AzRat) : Float32 :=
  emulateFinishZ32 ((isZero32 x || isZero32 y) && (signNeg32 x != signNeg32 y) &&
    (isZero32 z || w.num == 0) &&
    (signNeg32 z == !w.sign))
    (mulSubMulRatPrecRound (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) w 24 .Nearest)

end Azurite.AzBigExpFloat
