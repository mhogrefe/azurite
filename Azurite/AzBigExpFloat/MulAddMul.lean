/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.AddMul
public import Azurite.AzBigExpFloat.Float32Emulate

@[expose] public section

/-!
# Sums and differences of two products

`mulAddMulPrecRound x y z w p mode` is `x·y + z·w` with a single rounding, and
`mulSubMulPrecRound` is `x·y − z·w`: both products are formed exactly (`exactMul`) and one
correctly rounded addition or subtraction follows.  Special values follow `Spec.mul` then
`Spec.add`: a `NaN` anywhere, `0 · (±∞)`, or `∞ − ∞` give `NaN`.

`mulAddMulFloat64`/`mulSubMulFloat64` are the correctly rounded `Float` versions.
-/

namespace Azurite.AzBigExpFloat

/-- `x·y + z·w` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def mulAddMulPrecRound (x y z w : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  addPrecRound (exactMul x y) (exactMul z w) p mode

/-- `x·y − z·w` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def mulSubMulPrecRound (x y z w : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  subPrecRound (exactMul x y) (exactMul z w) p mode

/-- The precision for `mulAddMul`/`mulSubMul`: the largest of the operands'. -/
def fusedPrecision₄ (x y z w : AzBigExpFloat) : Nat :=
  max (combinedPrecision x y) (combinedPrecision z w)

/-- `x·y + z·w`, exact (Malachite's `BigExponentFloat` `mul_add_mul`). -/
def mulAddMul (x y z w : AzBigExpFloat) : AzBigExpFloat := exactAdd (exactMul x y) (exactMul z w)

/-- `x·y − z·w`, exact (Malachite's `BigExponentFloat` `mul_sub_mul`). -/
def mulSubMul (x y z w : AzBigExpFloat) : AzBigExpFloat := exactSub (exactMul x y) (exactMul z w)

/-- The correctly rounded `x·y + z·w` on `Float`s: one rounding of the exact value; an exact zero is
`−0` only when `x·y` and `z·w` are both `−0` (Malachite's zero-sign rule). -/
def mulAddMulFloat64 (x y z w : Float) : Float :=
  emulateFinishZ ((isZero64 x || isZero64 y) && (signNeg64 x != signNeg64 y) &&
    (isZero64 z || isZero64 w) &&
    (signNeg64 z != signNeg64 w))
    (mulAddMulPrecRound (ofFloat64 x) (ofFloat64 y) (ofFloat64 z) (ofFloat64 w) 53 .Nearest)

/-- The correctly rounded `x·y − z·w` on `Float`s: one rounding of the exact value; an exact zero is
`−0` only when `x·y` and `−z·w` are both `−0` (Malachite's zero-sign rule). -/
def mulSubMulFloat64 (x y z w : Float) : Float :=
  emulateFinishZ ((isZero64 x || isZero64 y) && (signNeg64 x != signNeg64 y) &&
    (isZero64 z || isZero64 w) &&
    (signNeg64 z == signNeg64 w))
    (mulSubMulPrecRound (ofFloat64 x) (ofFloat64 y) (ofFloat64 z) (ofFloat64 w) 53 .Nearest)

/-- The correctly rounded `x·y + z·w` on `Float32`s: one rounding of the exact value; an exact zero
is `−0` only when `x·y` and `z·w` are both `−0` (Malachite's zero-sign rule). -/
def mulAddMulFloat32 (x y z w : Float32) : Float32 :=
  emulateFinishZ32 ((isZero32 x || isZero32 y) && (signNeg32 x != signNeg32 y) &&
    (isZero32 z || isZero32 w) &&
    (signNeg32 z != signNeg32 w))
    (mulAddMulPrecRound (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) (ofFloat32 w) 24 .Nearest)

/-- The correctly rounded `x·y − z·w` on `Float32`s: one rounding of the exact value; an exact zero
is `−0` only when `x·y` and `−z·w` are both `−0` (Malachite's zero-sign rule). -/
def mulSubMulFloat32 (x y z w : Float32) : Float32 :=
  emulateFinishZ32 ((isZero32 x || isZero32 y) && (signNeg32 x != signNeg32 y) &&
    (isZero32 z || isZero32 w) &&
    (signNeg32 z == signNeg32 w))
    (mulSubMulPrecRound (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) (ofFloat32 w) 24 .Nearest)

end Azurite.AzBigExpFloat
