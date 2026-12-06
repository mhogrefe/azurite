/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.RoundScaled
public import Azurite.AzNat.Mul
public import Azurite.AzNat.Square
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Multiplication and squaring

MCA §3.3, Algorithm FPmultiply: the exact product of `±n₁ · 2^(e₁ − p₁)` and `±n₂ · 2^(e₂ − p₂)`
is `±(n₁ n₂) · 2^((e₁ − p₁) + (e₂ − p₂))`, so the significands are multiplied in full (the
`p₁`- and `p₂`-bit cores, no truncation to `n + g` digits) and the product rounded once with
`roundScaled`.  A short product (MCA Algorithm 3.4) only approximates the high part and would need
a fallback to decide the rounding and the comparison; it is left for a later performance pass.

Correctness: `Equiv/Mul.lean` (`mulPrecRound_eq_liftVal₂`, `sqrPrecRound_eq_liftE`).
-/

namespace Azurite.AzBigExpFloat

/-- `x · y` rounded to precision `p` with `mode`, and the comparison with the exact product.
`0 · (±∞)` is `NaN`; the sign of an infinite product is the product of the signs. -/
def mulPrecRound (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match x, y with
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | infinity s, infinity t => (infinity (s == t), .eq)
  | infinity _, zero => (nan, .eq)
  | zero, infinity _ => (nan, .eq)
  | infinity s, finite t _ _ _ _ => (infinity (s == t), .eq)
  | finite s _ _ _ _, infinity t => (infinity (s == t), .eq)
  | zero, _ => (zero, .eq)
  | _, zero => (zero, .eq)
  | finite s e₁ p₁ m₁ _, finite t e₂ p₂ m₂ _ =>
    roundScaled (s == t) (coreSignificand p₁ m₁ * coreSignificand p₂ m₂)
      (e₁ - (AzNat.ofNat p₁).toAzInt + (e₂ - (AzNat.ofNat p₂).toAzInt)) p mode

/-- `x²` rounded to precision `p` with `mode`, and the comparison with the exact square; the
significand is squared with `AzNat.square`. -/
def sqrPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity _ => (infinity true, .eq)
  | zero => (zero, .eq)
  | finite _ e q m _ =>
    let w := e - (AzNat.ofNat q).toAzInt
    roundScaled true (AzNat.square (coreSignificand q m)) (w + w) p mode

/-- The precision at which the product of two floats is exact: the sum of their precisions. -/
def exactProductPrec (y z : AzBigExpFloat) : Nat := y.precision?.getD 1 + z.precision?.getD 1

/-- `y · z` exactly (special values as for `mulPrecRound`). -/
def exactMul (y z : AzBigExpFloat) : AzBigExpFloat :=
  (mulPrecRound y z (exactProductPrec y z) .Floor).1

/-- `x · y` is exact (Malachite's `BigExponentFloat` stores no precision): `exactMul`. -/
instance : Mul AzBigExpFloat := ⟨exactMul⟩

/-- `x²` exactly (Malachite's `Square` for `BigExponentFloat`, which stores no precision):
`exactMul x x`. -/
def sqr (x : AzBigExpFloat) : AzBigExpFloat := exactMul x x

end Azurite.AzBigExpFloat
