/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.SinhCosh
public import Azurite.AzComplexBigExpFloat.Equiv.SinCos

@[expose] public section

/-!
# Correct rounding of `sinh z` and `cosh z`

* `sinhPrecRound_eq_liftC`, `coshPrecRound_eq_liftC`: for **all** operands the functions are the lifts of the specifications
  `CSpec.sinh` and `CSpec.cosh`, whose parts are `CSpec.trigHyp`.
* `sinhPrecRound_eq_roundC`, `coshPrecRound_eq_roundC`: for a finite `z` the results are `Complex.sinh z` and `Complex.cosh z`
  with the two parts correctly rounded, independently, in every pair of precisions and modes.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `sinh v`. -/
noncomputable def sinh (v : CVal) : CVal := (trigHyp false true v.2 v.1, trigHyp true false v.2 v.1)

/-- `cosh v`. -/
noncomputable def cosh (v : CVal) : CVal := (trigHyp false false v.2 v.1, trigHyp true true v.2 v.1)

end CSpec

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`sinh z`** is the lift of `CSpec.sinh`, for all operands. -/
theorem sinhPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    sinhPrecRound z pRe pIm mRe mIm = liftC CSpec.sinh z pRe pIm mRe mIm := by
  unfold sinhPrecRound liftC CSpec.sinh
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPart_eq, sinCosPart_eq]
  rfl

/-- **`cosh z`** is the lift of `CSpec.cosh`, for all operands. -/
theorem coshPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    coshPrecRound z pRe pIm mRe mIm = liftC CSpec.cosh z pRe pIm mRe mIm := by
  unfold coshPrecRound liftC CSpec.cosh
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPart_eq, sinCosPart_eq]
  rfl

theorem sinh_ofComplex (c : ℂ) : CSpec.sinh (CVal.ofComplex c) = CVal.ofComplex (Complex.sinh c) := by
  unfold CSpec.sinh CVal.ofComplex
  rw [trigHyp_coe, trigHyp_coe]
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  conv_rhs => rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  unfold trigHypVal
  refine Prod.ext ?_ ?_ <;>
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, mul_comm]

theorem cosh_ofComplex (c : ℂ) : CSpec.cosh (CVal.ofComplex c) = CVal.ofComplex (Complex.cosh c) := by
  unfold CSpec.cosh CVal.ofComplex
  rw [trigHyp_coe, trigHyp_coe]
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  conv_rhs => rw [e, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  unfold trigHypVal
  refine Prod.ext ?_ ?_ <;>
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, mul_comm]

variable {z : AzComplexBigExpFloat}

/-- **`sinh z` is correctly rounded.** -/
theorem sinhPrecRound_eq_roundC (hz : z.isFinite = true) :
    sinhPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.sinh (toComplex z)) := by
  rw [sinhPrecRound_eq_liftC, liftC_finite (g := Complex.sinh) hz (sinh_ofComplex _)]

/-- **`cosh z` is correctly rounded.** -/
theorem coshPrecRound_eq_roundC (hz : z.isFinite = true) :
    coshPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.cosh (toComplex z)) := by
  rw [coshPrecRound_eq_liftC, liftC_finite (g := Complex.cosh) hz (cosh_ofComplex _)]

omit [NeZero pRe] [NeZero pIm] in
/-- **`sinhCoshPrecRound`** gives the values of the two functions. -/
theorem sinhCoshPrecRound_eq (z : AzComplexBigExpFloat) : sinhCoshPrecRound z pRe pIm mRe mIm
    = (sinhPrecRound z pRe pIm mRe mIm, coshPrecRound z pRe pIm mRe mIm) := rfl

end

end Azurite.AzComplexBigExpFloat
