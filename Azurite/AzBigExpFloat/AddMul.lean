/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Add
public import Azurite.AzBigExpFloat.Mul
public import Azurite.AzBigExpFloat.Float64Emulate
public import Azurite.AzBigExpFloat.Float32Emulate

@[expose] public section

/-!
# Fused multiply-add and multiply-subtract

`addMulPrecRound x y z p mode` is `x + y·z` with a single rounding, and `subMulPrecRound` is
`x − y·z`.  The product of two floats of precisions `q₁` and `q₂` is exact at precision
`q₁ + q₂` (`exactMul`, a `mulPrecRound` that loses nothing, `Equiv/AddMul.lean`), so the fused
operations are an exact product followed by one correctly rounded addition or subtraction.
Special values follow `Spec.mul` then `Spec.add`: a `NaN` anywhere, `0 · (±∞)`, or `∞ − ∞`
give `NaN`.

`addMulFloat64`/`subMulFloat64` are the correctly rounded `Float` versions (IEEE `fma`).
-/

namespace Azurite.AzBigExpFloat

/-- `x + y·z` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def addMulPrecRound (x y z : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  addPrecRound x (exactMul y z) p mode

/-- `x − y·z` rounded once to precision `p` with `mode`, with the comparison against the exact
value. -/
def subMulPrecRound (x y z : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  subPrecRound x (exactMul y z) p mode

/-- The precision for `addMul`/`subMul`: the largest of the operands'. -/
def fusedPrecision (x y z : AzBigExpFloat) : Nat :=
  max (combinedPrecision x y) (z.precision?.getD 1)

/-- `x + y·z`, exact (Malachite's `BigExponentFloat` `add_mul`: no precision is stored). -/
def addMul (x y z : AzBigExpFloat) : AzBigExpFloat := exactAdd x (exactMul y z)

/-- `x − y·z`, exact (Malachite's `BigExponentFloat` `sub_mul`). -/
def subMul (x y z : AzBigExpFloat) : AzBigExpFloat := exactSub x (exactMul y z)

/-- The correctly rounded `x + y·z` on `Float`s (IEEE `fma`): one rounding of the exact value; an
exact zero is `−0` only when `x` and `y·z` are both `−0` (Malachite's zero-sign rule). -/
def addMulFloat64 (x y z : Float) : Float :=
  emulateFinishZ (isNegZero64 x && (isZero64 y || isZero64 z) && (signNeg64 y != signNeg64 z))
    (addMulPrecRound (ofFloat64 x) (ofFloat64 y) (ofFloat64 z) 53 .Nearest)

/-- The correctly rounded `x − y·z` on `Float`s: one rounding of the exact value; an exact zero is
`−0` only when `x` and `−y·z` are both `−0` (Malachite's zero-sign rule). -/
def subMulFloat64 (x y z : Float) : Float :=
  emulateFinishZ (isNegZero64 x && (isZero64 y || isZero64 z) && (signNeg64 y == signNeg64 z))
    (subMulPrecRound (ofFloat64 x) (ofFloat64 y) (ofFloat64 z) 53 .Nearest)

/-- The correctly rounded `x + y·z` on `Float32`s (IEEE `fma`): one rounding of the exact value; an
exact zero is `−0` only when `x` and `y·z` are both `−0` (Malachite's zero-sign rule). -/
def addMulFloat32 (x y z : Float32) : Float32 :=
  emulateFinishZ32 (isNegZero32 x && (isZero32 y || isZero32 z) && (signNeg32 y != signNeg32 z))
    (addMulPrecRound (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) 24 .Nearest)

/-- The correctly rounded `x − y·z` on `Float32`s: one rounding of the exact value; an exact zero is
`−0` only when `x` and `−y·z` are both `−0` (Malachite's zero-sign rule). -/
def subMulFloat32 (x y z : Float32) : Float32 :=
  emulateFinishZ32 (isNegZero32 x && (isZero32 y || isZero32 z) && (signNeg32 y == signNeg32 z))
    (subMulPrecRound (ofFloat32 x) (ofFloat32 y) (ofFloat32 z) 24 .Nearest)

end Azurite.AzBigExpFloat
