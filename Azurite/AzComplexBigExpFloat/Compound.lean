/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.CompoundParts
public import Azurite.AzComplexBigExpFloat.Pow
public import Azurite.AzComplexBigExpFloat.PowGaussianRat

@[expose] public section

/-!
# The compound function `(1 + z)^n`

`compoundPrecRound z n` is `(1 + z)^n` for an integer `n`, each part rounded once, independently.  The sum `1 + z` is not rounded first.
For a finite `z ≠ −1` the parts are those of `CompoundParts.lean`.  The other values are those of `z ^ w` at the base `1 + z`
(`Pow.lean`): `(1 + z)^0 = 1` for every `z`, also for `NaN`, and for `z = −1` the value is `0` for `n > 0` and `NaN` for `n < 0`, since the zero
has no sign here.  The real function `AzBigExpFloat.compound` is `NaN` for `x < −1`; here `1 + z` may be any number, so
`(1 + (−3))^3 = −8`.

`compoundGaussianRatPrecRound w n` is the same for a Gaussian rational, where `1 + w` is exact.

`Equiv/Compound.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat (fval)

/-- The base `1 + z`, if `z = −1` or a part of `z` is not finite.  A finite real part next to an imaginary part that is not finite does
not matter for the power, and is replaced by `0`. -/
def specialBase (z : AzComplexBigExpFloat) : AzComplexBigExpFloat := ⟨if z.re.isFinite then .zero else z.re, z.im⟩

/-- Is `z` finite and not `−1`? -/
def compoundFinite (z : AzComplexBigExpFloat) : Prop :=
  z.re.isFinite = true ∧ z.im.isFinite = true ∧ ¬ (z.im.isZero = true ∧ AzBigExpFloat.eqIEEE z.re (-.one) = true)

instance (z : AzComplexBigExpFloat) : Decidable (compoundFinite z) := by unfold compoundFinite; infer_instance

/-- A part of `(1 + z)^n`, by the rule for `z ^ w`. -/
def compoundRulePart (sn : Bool) (z : AzComplexBigExpFloat) (n : AzInt) (p : Nat) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if n ≠ 0 ∧ compoundFinite z then AzBigExpFloat.compoundPart sn z.re z.im n p mode
  else powPart false sn (specialBase z) ⟨.ofAzInt n, .zero⟩ p mode

/-- `(1 + z)^n`, by the rule for `z ^ w`, also for `z = −1`. -/
def compoundRulePrecRound (z : AzComplexBigExpFloat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (compoundRulePart false z n pRe mRe) (compoundRulePart true z n pIm mIm)

/-- `(1 + z)^n`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, and for `z = −1`
and `n < 0`). -/
def compoundPrecRound (z : AzComplexBigExpFloat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if z.im.isZero && AzBigExpFloat.eqIEEE z.re (-.one) && decide (n < 0) then (nan, .eq, .eq)
  else compoundRulePrecRound z n pRe pIm mRe mIm

/-- `(1 + w)^n` for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def compoundGaussianRatPrecRound (w : AzGaussianRat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gaussianRatPowGaussianRatPrecRound (1 + w) (.ofParts n.toAzRat 0) pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
