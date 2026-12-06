/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Hyperbolic
public import Azurite.AzFloat.Equiv.Trig
public import Azurite.AzBigExpFloat.Equiv.Acosh
public import Azurite.AzBigExpFloat.Equiv.Acoth
public import Azurite.AzBigExpFloat.Equiv.Acsch
public import Azurite.AzBigExpFloat.Equiv.Asech
public import Azurite.AzBigExpFloat.Equiv.Asinh
public import Azurite.AzBigExpFloat.Equiv.Atanh
public import Azurite.AzBigExpFloat.Equiv.Cosh
public import Azurite.AzBigExpFloat.Equiv.Coth
public import Azurite.AzBigExpFloat.Equiv.Csch
public import Azurite.AzBigExpFloat.Equiv.Gd
public import Azurite.AzBigExpFloat.Equiv.GdInv
public import Azurite.AzBigExpFloat.Equiv.Sech
public import Azurite.AzBigExpFloat.Equiv.Sinh
public import Azurite.AzBigExpFloat.Equiv.SinhCosh
public import Azurite.AzBigExpFloat.Equiv.SinhRat
public import Azurite.AzBigExpFloat.Equiv.Tanh

@[expose] public section

/-!
# Correctness of the hyperbolic functions on `AzFloat`

Each function is `fitRange` of its correctly rounded `AzBigExpFloat` value, so
`toVal_fitRange_finite` and `tag_fitRange_roundVal` give its value and `Ordering`; at `−0`,
`csch`, `coth` and `acsch` are the reflection of their value at `+0`; `sinhCosh` is the pair of
`sinh` and `cosh`.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem sinhPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinhPrecRound x p mode
      = fitRange (liftVal Spec.sinh x.big p mode) p mode x.signBit := by
  rw [sinhPrecRound, AzBigExpFloat.sinhPrecRound_eq_liftVal]

theorem sinhRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinhRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.sinh (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [sinhRatPrecRound, AzBigExpFloat.sinhRatPrecRound_eq]

theorem coshPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    coshPrecRound x p mode
      = fitRange (liftVal Spec.cosh x.big p mode) p mode true := by
  rw [coshPrecRound, AzBigExpFloat.coshPrecRound_eq_liftVal]

theorem coshRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    coshRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.cosh (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [coshRatPrecRound, AzBigExpFloat.coshRatPrecRound_eq]

theorem tanhPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanhPrecRound x p mode
      = fitRange (liftVal Spec.tanh x.big p mode) p mode x.signBit := by
  rw [tanhPrecRound, AzBigExpFloat.tanhPrecRound_eq_liftVal]

theorem tanhRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanhRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.tanh (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [tanhRatPrecRound, AzBigExpFloat.tanhRatPrecRound_eq]

theorem sechPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sechPrecRound x p mode
      = fitRange (liftVal Spec.sech x.big p mode) p mode true := by
  rw [sechPrecRound, AzBigExpFloat.sechPrecRound_eq_liftVal]

theorem sechRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sechRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.sech (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [sechRatPrecRound, AzBigExpFloat.sechRatPrecRound_eq]

theorem cschPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    cschPrecRound x p mode
      = fitRange (liftVal Spec.csch x.big p mode) p mode x.signBit := by
  simp only [cschPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cschLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cschPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    cschPrecRound x p mode
      = reflectNeg (cschPrecRound posZero p) mode := by
  rw [cschPrecRound, hx]
  rfl

theorem cschRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cschRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.csch (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [cschRatPrecRound, AzBigExpFloat.cschRatLimPrecRound_eq]

theorem cothPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    cothPrecRound x p mode
      = fitRange (liftVal Spec.coth x.big p mode) p mode true := by
  simp only [cothPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.cothLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem cothPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    cothPrecRound x p mode
      = reflectNeg (cothPrecRound posZero p) mode := by
  rw [cothPrecRound, hx]
  rfl

theorem cothRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cothRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.coth (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [cothRatPrecRound, AzBigExpFloat.cothRatLimPrecRound_eq]

theorem asinhPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asinhPrecRound x p mode
      = fitRange (liftVal Spec.asinh x.big p mode) p mode x.signBit := by
  rw [asinhPrecRound, AzBigExpFloat.asinhPrecRound_eq_liftVal]

theorem asinhRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asinhRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.asinh (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [asinhRatPrecRound, AzBigExpFloat.asinhRatPrecRound_eq]

theorem acoshPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acoshPrecRound x p mode
      = fitRange (liftVal Spec.acosh x.big p mode) p mode true := by
  rw [acoshPrecRound, AzBigExpFloat.acoshPrecRound_eq_liftVal]

theorem acoshRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acoshRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acosh (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [acoshRatPrecRound, AzBigExpFloat.acoshRatPrecRound_eq]

theorem atanhPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atanhPrecRound x p mode
      = fitRange (liftVal Spec.atanh x.big p mode) p mode x.signBit := by
  rw [atanhPrecRound, AzBigExpFloat.atanhPrecRound_eq_liftVal]

theorem atanhRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atanhRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.atanh (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [atanhRatPrecRound, AzBigExpFloat.atanhRatPrecRound_eq]

theorem asechPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asechPrecRound x p mode
      = fitRange (liftVal Spec.asech x.big p mode) p mode true := by
  rw [asechPrecRound, AzBigExpFloat.asechPrecRound_eq_liftVal]

theorem asechRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    asechRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.asech (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [asechRatPrecRound, AzBigExpFloat.asechRatPrecRound_eq]

theorem acschPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    acschPrecRound x p mode
      = fitRange (liftVal Spec.acsch x.big p mode) p mode x.signBit := by
  simp only [acschPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.acschLimPrecRound_eq_liftVal]

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem acschPrecRound_of_negZero (x : AzFloat)  (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    acschPrecRound x p mode
      = reflectNeg (acschPrecRound posZero p) mode := by
  rw [acschPrecRound, hx]
  rfl

theorem acschRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acschRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acsch (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [acschRatPrecRound, AzBigExpFloat.acschRatLimPrecRound_eq]

theorem acothPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acothPrecRound x p mode
      = fitRange (liftVal Spec.acoth x.big p mode) p mode x.signBit := by
  rw [acothPrecRound, AzBigExpFloat.acothPrecRound_eq_liftVal]

theorem acothRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    acothRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.acoth (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [acothRatPrecRound, AzBigExpFloat.acothRatPrecRound_eq]

theorem gdPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gdPrecRound x p mode
      = fitRange (liftVal Spec.gd x.big p mode) p mode x.signBit := by
  rw [gdPrecRound, AzBigExpFloat.gdPrecRound_eq_liftVal]

theorem gdInvPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gdInvPrecRound x p mode
      = fitRange (liftVal Spec.gdInv x.big p mode) p mode x.signBit := by
  rw [gdInvPrecRound, AzBigExpFloat.gdInvPrecRound_eq_liftVal]

theorem gdRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gdRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.gd (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode q.sign := by
  rw [gdRatPrecRound, AzBigExpFloat.gdRatPrecRound_eq]

theorem gdInvRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gdInvRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.gdInv (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode q.sign := by
  rw [gdInvRatPrecRound, AzBigExpFloat.gdInvRatPrecRound_eq]


theorem sinhCoshPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    sinhCoshPrecRound x p mode = (sinhPrecRound x p mode, coshPrecRound x p mode) := by
  simp only [sinhCoshPrecRound, AzBigExpFloat.sinhCoshPrecRound_eq, sinhPrecRound, coshPrecRound]

theorem sinhCoshRatPrecRound_eq (q : AzRat) (p : ℕ) (mode : RoundingMode) :
    sinhCoshRatPrecRound q p mode = (sinhRatPrecRound q p mode, coshRatPrecRound q p mode) := by
  simp only [sinhCoshRatPrecRound, AzBigExpFloat.sinhCoshRatPrecRound_eq, sinhRatPrecRound,
    coshRatPrecRound]

end Azurite.AzFloat
