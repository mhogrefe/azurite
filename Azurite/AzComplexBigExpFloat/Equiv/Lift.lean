/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzBigExpFloat.Equiv.MulAddMul
public import Azurite.AzBigExpFloat.Equiv.Div
public import Azurite.AzBigExpFloat.Equiv.Sum
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Lifting complex specifications to complex floats

The complex counterparts of `AzBigExpFloat.roundVal`, `liftVal`, `liftVal₂`.  A specification value
is a pair of extended reals, each possibly undefined (`CVal`): the two parts of a complex float are
independent, and by Annex G of the C99 standard an operation may be defined although a part of an
operand is `NaN`, so a specification is a function of the pairs.

* `toCVal z`: the specification value of `z`.  `CVal.ofComplex c`: that of a complex number.
* `roundCVal pRe pIm mRe mIm v`: the two parts of `v`, **rounded independently**, the real part to
  `(pRe, mRe)` and the imaginary part to `(pIm, mIm)`, with the two comparisons.
* `liftC f z pRe pIm mRe mIm`, `liftC₂ f z w …`: the lift of a specification `f` to floats; `liftRC`
  lifts a function from the extended reals, and `liftCR` one to the extended reals.
* `roundC … c`: the case of a complex number, `roundCVal` at `CVal.ofComplex c` (`roundC_eq`).  For a
  finite `z` with value `toComplex z`, `liftC f z … = roundC … (g (toComplex z))` when `f` agrees with
  `g` on complex numbers (`liftC_finite`, `liftC₂_finite`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- A specification value: two extended reals, each possibly undefined (`NaN`). -/
abbrev CVal : Type := Option EReal × Option EReal

/-- The specification value of a complex number. -/
noncomputable def CVal.ofComplex (c : ℂ) : CVal :=
  (some ((c.re : ℝ) : EReal), some ((c.im : ℝ) : EReal))

/-- The specification value of a complex float. -/
noncomputable def toCVal (z : AzComplexBigExpFloat) : CVal := (z.re.toVal, z.im.toVal)

/-- The value of a complex float with finite components (`0` stands in for a non-finite
component). -/
noncomputable def toComplex (z : AzComplexBigExpFloat) : ℂ := ⟨fval z.re, fval z.im⟩

@[simp] theorem toComplex_re (z : AzComplexBigExpFloat) : (toComplex z).re = fval z.re := rfl
@[simp] theorem toComplex_im (z : AzComplexBigExpFloat) : (toComplex z).im = fval z.im := rfl

theorem isFinite_iff (z : AzComplexBigExpFloat) :
    z.isFinite = true ↔ z.re.isFinite = true ∧ z.im.isFinite = true := by
  unfold isFinite
  rw [Bool.and_eq_true]

theorem toCVal_of_isFinite {z : AzComplexBigExpFloat} (h : z.isFinite = true) :
    toCVal z = CVal.ofComplex (toComplex z) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp h
  rw [toCVal, toVal_of_isFinite h1, toVal_of_isFinite h2]
  rfl

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- Round the two parts of a specification value **independently**, the real part to `(pRe, mRe)`
and the imaginary part to `(pIm, mIm)`, with the two comparisons. -/
noncomputable def roundCVal (v : CVal) : Rounded :=
  pair (roundVal pRe mRe v.1) (roundVal pIm mIm v.2)

/-- A complex number with both parts correctly rounded, and the two comparisons. -/
noncomputable def roundC (c : ℂ) : Rounded := roundCVal pRe pIm mRe mIm (CVal.ofComplex c)

theorem roundC_eq (c : ℂ) :
    roundC pRe pIm mRe mIm c = pair (roundVal pRe mRe (some ((c.re : ℝ) : EReal)))
      (roundVal pIm mIm (some ((c.im : ℝ) : EReal))) := rfl

end

/-- Lift a specification to complex floats: apply it to the value and round the two parts of the
result independently. -/
noncomputable def liftC (f : CVal → CVal) (z : AzComplexBigExpFloat) (pRe pIm : ℕ) [NeZero pRe]
    [NeZero pIm] (mRe mIm : RoundingMode) : Rounded :=
  roundCVal pRe pIm mRe mIm (f (toCVal z))

/-- Lift a binary specification to complex floats. -/
noncomputable def liftC₂ (f : CVal → CVal → CVal) (z w : AzComplexBigExpFloat) (pRe pIm : ℕ)
    [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) : Rounded :=
  roundCVal pRe pIm mRe mIm (f (toCVal z) (toCVal w))

/-- Lift a complex-valued specification on real values to a real float (`NaN` gives `NaN` in both
parts). -/
noncomputable def liftRC (f : EReal → CVal) (x : AzBigExpFloat) (pRe pIm : ℕ) [NeZero pRe]
    [NeZero pIm] (mRe mIm : RoundingMode) : Rounded :=
  roundCVal pRe pIm mRe mIm (match x.toVal with
    | some a => f a
    | none => (none, none))

/-- Lift a real-valued specification to complex floats. -/
noncomputable def liftCR (f : CVal → Option EReal) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  roundVal p mode (f (toCVal z))

/-- At a finite float, the lift of a specification that is `g` on complex numbers rounds the value of
`g`. -/
theorem liftC_finite {f : CVal → CVal} {g : ℂ → ℂ} {z : AzComplexBigExpFloat}
    (hz : z.isFinite = true)
    (hf : f (CVal.ofComplex (toComplex z)) = CVal.ofComplex (g (toComplex z))) (pRe pIm : ℕ)
    [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) :
    liftC f z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (g (toComplex z)) := by
  rw [liftC, toCVal_of_isFinite hz, hf, roundC]

theorem liftC₂_finite {f : CVal → CVal → CVal} {g : ℂ → ℂ → ℂ} {z w : AzComplexBigExpFloat}
    (hz : z.isFinite = true) (hw : w.isFinite = true)
    (hf : f (CVal.ofComplex (toComplex z)) (CVal.ofComplex (toComplex w))
      = CVal.ofComplex (g (toComplex z) (toComplex w))) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm]
    (mRe mIm : RoundingMode) :
    liftC₂ f z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (g (toComplex z) (toComplex w)) := by
  rw [liftC₂, toCVal_of_isFinite hz, toCVal_of_isFinite hw, hf, roundC]

end Azurite.AzComplexBigExpFloat
