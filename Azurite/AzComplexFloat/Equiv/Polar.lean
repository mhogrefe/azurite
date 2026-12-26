/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Polar
public import Azurite.AzComplexFloat.Equiv.Arith
public import Azurite.AzFloat.Equiv.Trig
public import Azurite.AzComplexBigExpFloat.Equiv.Polar

@[expose] public section

/-!
# Correctness of the absolute value, the argument and the polar form on `AzComplexFloat`

`absPrecRound_eq`, `fromPolarFormUnitPrecRound_eq` and `fromPolarFormUnitRatPrecRound_eq`: for **all**
operands, the results are the correct roundings of the specifications in
`AzComplexBigExpFloat/Equiv/Polar.lean`, fitted into the exponent range.  The arguments are the real
functions `atan2` with their signed zeros by definition, whose correctness is in
`AzFloat/Equiv/Trig.lean`, and the polar forms are pairs of absolute values and arguments.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat
open AzComplexBigExpFloat (AngleUnit CSpec.fromPolar CSpec.angle)

/-- **`|z|`.** -/
theorem absPrecRound_eq (z : AzComplexFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    absPrecRound z p mode
      = AzFloat.fitRange (roundVal p mode (AzComplexBigExpFloat.CSpec.abs z.toCVal)) p mode true := by
  rw [absPrecRound, AzComplexBigExpFloat.absPrecRound_eq]
  rfl

/-- **The argument of `w` in `u`ths of a turn.** -/
theorem argWithPeriodGaussianRatPrecRound_eq (w : AzGaussianRat) (u : UInt64) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : argWithPeriodGaussianRatPrecRound w u p mode
      = AzFloat.fitRange (roundVal p mode
          (some ((Complex.arg w.toComplex * u.toNat / (2 * Real.pi) : ℝ) : EReal))) p mode w.im.sign := by
  rw [← AzComplexBigExpFloat.argWithPeriodGaussianRatPrecRound_eq]
  rfl

/-- **The argument of `w` in half turns.** -/
theorem argPiGaussianRatPrecRound_eq (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    argPiGaussianRatPrecRound w p mode = AzFloat.fitRange (roundVal p mode
      (some ((Complex.arg w.toComplex / Real.pi : ℝ) : EReal))) p mode true := by
  rw [← AzComplexBigExpFloat.argPiGaussianRatPrecRound_eq]
  rfl

variable (κ : AngleUnit) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`r cos θ + (r sin θ) i`**, the angle in the unit `κ`. -/
theorem fromPolarFormUnitPrecRound_eq (r θ : AzFloat) : fromPolarFormUnitPrecRound κ r θ pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundCVal pRe pIm mRe mIm
        (CSpec.fromPolar r.big.toVal (CSpec.angle κ θ.big.toVal))) pRe pIm mRe mIm
      (polarZeroSigns κ r θ).1 (polarZeroSigns κ r θ).2 := by
  rw [fromPolarFormUnitPrecRound, AzComplexBigExpFloat.fromPolarFormUnitPrecRound_eq]

/-- **`r cos θ + (r sin θ) i`** for rationals, the angle in the unit `κ`. -/
theorem fromPolarFormUnitRatPrecRound_eq (r θ : AzRat) :
    fromPolarFormUnitRatPrecRound κ r θ pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundCVal pRe pIm mRe mIm
          (CSpec.fromPolar (some ((((AzRat.toRat r : ℚ) : ℝ) : ℝ) : EReal))
            (CSpec.angle κ (some ((((AzRat.toRat θ : ℚ) : ℝ) : ℝ) : EReal))))) pRe pIm mRe mIm
        (polarZeroSignsRat r θ).1 (polarZeroSignsRat r θ).2 := by
  rw [fromPolarFormUnitRatPrecRound, AzComplexBigExpFloat.fromPolarFormUnitRatPrecRound_eq]

end Azurite.AzComplexFloat
