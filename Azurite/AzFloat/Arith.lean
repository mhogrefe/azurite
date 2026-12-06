/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Basic
public import Azurite.AzBigExpFloat.Add
public import Azurite.AzBigExpFloat.Mul
public import Azurite.AzBigExpFloat.Div
public import Azurite.AzBigExpFloat.Sqrt

@[expose] public section

/-!
# Arithmetic on `AzFloat`

Each operation is the `AzBigExpFloat` operation followed by `fitRange`, with the sign of a zero
result chosen by Malachite's rules: a sum of two zeros of the same sign keeps it, any other zero
sum (including exact cancellation `x + (−x)`) is `+0` except in `Floor` mode, where it is `−0`; a
zero product or quotient has the exclusive-or of the operand signs; `√(−0) = −0`.
-/

namespace Azurite.AzBigExpFloat

@[simp] theorem inRange_neg (x : AzBigExpFloat) : x.neg.inRange = x.inRange := by
  cases x <;> rfl

@[simp] theorem inRange_abs (x : AzBigExpFloat) : x.abs.inRange = x.inRange := by
  cases x <;> rfl

end Azurite.AzBigExpFloat

namespace Azurite.AzFloat

/-- Negation; `−(+0) = −0` and `−(−0) = +0`. -/
def neg (x : AzFloat) : AzFloat :=
  if x.big.isZero then zero x.negZero
  else ⟨x.big.neg, false, by rw [AzBigExpFloat.inRange_neg]; exact x.inRange,
    fun h => nomatch h⟩

instance : Neg AzFloat := ⟨neg⟩

/-- Absolute value; `|−0| = +0`. -/
def abs (x : AzFloat) : AzFloat :=
  ⟨x.big.abs, false, by rw [AzBigExpFloat.inRange_abs]; exact x.inRange, fun h => nomatch h⟩

/-- The sign bit as a `Bool` (`true` for positive), `true` for `NaN`. -/
def signBit (x : AzFloat) : Bool := x.signBit?.getD true

/-- The sign of a zero sum `x + y` in `mode` (`true` for `+0`): two zeros of the same sign keep
it; otherwise `+0`, except `−0` in `Floor` mode. -/
def addZeroSign (x y : AzFloat) (mode : RoundingMode) : Bool :=
  if x.isZero && y.isZero && x.negZero == y.negZero then !x.negZero
  else mode != .Floor

/-- The precision of an operation without an explicit one: the larger operand precision
(Malachite's convention; `1` for operands without a precision). -/
def combinedPrecision (x y : AzFloat) : Nat := AzBigExpFloat.combinedPrecision x.big y.big

/-- `x + y` rounded to precision `p` with `mode`, with the comparison of the result against the
exact sum (Malachite's `add_prec_round`). -/
def addPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (x.big.addPrecRound y.big p mode) p mode (addZeroSign x y mode)

/-- `x − y` rounded to precision `p` with `mode` (Malachite's `sub_prec_round`). -/
def subPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (x.big.subPrecRound y.big p mode) p mode (addZeroSign x (-y) mode)

/-- `x · y` rounded to precision `p` with `mode` (Malachite's `mul_prec_round`). -/
def mulPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (x.big.mulPrecRound y.big p mode) p mode (x.signBit == y.signBit)

/-- `x²` rounded to precision `p` with `mode` (Malachite's `square_prec_round`). -/
def sqrPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (x.big.sqrPrecRound p mode) p mode true

/-- The quotient by a signed zero (Malachite's `Float`): `NaN` for a `NaN` or zero dividend,
otherwise the infinity with the exclusive-or of the signs (`AzBigExpFloat`, without a signed
zero, gives `NaN` for every division by zero). -/
def divByZero (x y : AzFloat) : AzFloat × Ordering :=
  if x.isNaN || x.isZero then (nan, .eq) else (infinity (x.signBit == y.signBit), .eq)

/-- `x / y` rounded to precision `p` with `mode` (Malachite's `div_prec_round`); division by `±0`
is `divByZero`. -/
def divPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if y.isZero then divByZero x y
  else fitRange (x.big.divPrecRound y.big p mode) p mode (x.signBit == y.signBit)

/-- `√x` rounded to precision `p` with `mode` (Malachite's `sqrt_prec_round`); `√(−0) = −0`. -/
def sqrtPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (x.big.sqrtPrecRound p mode) p mode (!x.negZero)

instance : Add AzFloat := ⟨fun x y => (addPrecRound x y (combinedPrecision x y) .Nearest).1⟩
instance : Sub AzFloat := ⟨fun x y => (subPrecRound x y (combinedPrecision x y) .Nearest).1⟩
instance : Mul AzFloat := ⟨fun x y => (mulPrecRound x y (combinedPrecision x y) .Nearest).1⟩
instance : Div AzFloat := ⟨fun x y => (divPrecRound x y (combinedPrecision x y) .Nearest).1⟩

/-- `√x` at the precision of `x`, rounded to nearest. -/
def sqrt (x : AzFloat) : AzFloat := (sqrtPrecRound x (x.precision?.getD 1) .Nearest).1

/-- `x²` at the precision of `x`, rounded to nearest. -/
def sqr (x : AzFloat) : AzFloat := (sqrPrecRound x (x.precision?.getD 1) .Nearest).1

end Azurite.AzFloat
