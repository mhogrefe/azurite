/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Pow
public import Azurite.AzComplexFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.TreeT

@[expose] public section

/-!
# Correctness of `z ^ w` on `AzComplexFloat`

`powOperandPrecRound_eq`: for **all** operands the parts are the fitted correct roundings of the rule
`e^(uL − vθ) (cos (uθ + vL) + i sin (uθ + vL))` of `CSpec.powRule`, where `θ` is the argument with signed zeros
(`PowOperand.argVal`).  `powPrecRound_eq`: for finite `z ≠ 0` whose imaginary part is not `−0`, and a finite `w`, they are the
fitted correct roundings of `z ^ w` in `ℂ`; for the imaginary part `−0`, `powPrecRound_eq_of_negZero` has the conjugate
of the power of the conjugates.  The signs of zero parts are `powZeroSigns`, which is a definition.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

/-! ### Conjugation -/

/-- The conjugate of a value. -/
noncomputable def conjC (v : CVal) : CVal := (v.1, v.2.map fun x => -x)

theorem map_neg_eq_zero {a : Option EReal} : (a.map fun x => -x) = some 0 ↔ a = some 0 := by
  cases a with
  | none => simp
  | some a => simp

theorem mulZ_map_neg_left (a b : Option EReal) :
    CSpec.mulZ (a.map fun x => -x) b = (CSpec.mulZ a b).map fun x => -x := by
  unfold CSpec.mulZ
  simp only [map_neg_eq_zero]
  split_ifs with h
  · simp
  · cases a with
    | none => rfl
    | some a =>
      cases b with
      | none => rfl
      | some b =>
        simp only [Option.map_some, CSpec.bind₂, Option.bind_some, Spec.mul]
        simp only [Option.some.injEq, not_or] at h
        rw [ite_eq_right (by simp [h.1, h.2]), ite_eq_right (by simp [h.1, h.2]), Option.map_some, EReal.neg_mul]

theorem mulZ_comm (a b : Option EReal) : CSpec.mulZ a b = CSpec.mulZ b a := by
  unfold CSpec.mulZ
  simp only [or_comm]
  split_ifs with h
  · rfl
  · cases a <;> cases b <;> simp [CSpec.bind₂, Spec.mul, mul_comm, or_comm]

theorem mulZ_map_neg_right (a b : Option EReal) :
    CSpec.mulZ a (b.map fun x => -x) = (CSpec.mulZ a b).map fun x => -x := by
  rw [mulZ_comm, mulZ_map_neg_left, mulZ_comm]

theorem add_map_neg (a b : Option EReal) : CSpec.bind₂ Spec.add (a.map fun x => -x) (b.map fun x => -x)
    = (CSpec.bind₂ Spec.add a b).map fun x => -x := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      show Spec.add (-a) (-b) = (Spec.add a b).map _
      induction a <;> induction b <;>
        simp [Spec.add, ← EReal.coe_neg, ← EReal.coe_add, add_comm]

theorem angle_map_neg (a : Option EReal) :
    CSpec.angle none (a.map fun x => -x) = (CSpec.angle none a).map fun x => -x := by
  cases a with
  | none => rfl
  | some a =>
    induction a with
    | top => simp [CSpec.angle]
    | bot => simp [CSpec.angle]
    | coe r => rw [Option.map_some, ← EReal.coe_neg, angle_coe, angle_coe]; rfl

theorem mulTrig_neg (r : Option EReal) (c : ℝ) :
    CSpec.mulTrig r (-c) = (CSpec.mulTrig r c).map fun x => -x := by
  unfold CSpec.mulTrig
  simp only [neg_eq_zero]
  split_ifs with h
  · simp
  · cases r with
    | none => rfl
    | some r => simp only [Option.map_some, EReal.coe_neg, mul_comm r, EReal.neg_mul]

theorem fromPolar_neg (r : Option EReal) (x : Option ℝ) :
    CSpec.fromPolar r (x.map fun x => -x) = conjC (CSpec.fromPolar r x) := by
  cases x with
  | some x =>
    unfold CSpec.fromPolar conjC
    simp only [Option.map_some, Real.cos_neg, Real.sin_neg, mulTrig_neg]
  | none =>
    unfold CSpec.fromPolar conjC
    simp only [Option.map_none]
    split_ifs <;> simp

/-- **The opposite argument** gives the conjugate of the power with the conjugate exponent. -/
theorem powRule_neg (L θ u v : Option EReal) : CSpec.powRule L (θ.map fun x => -x) u v
    = conjC (CSpec.powRule L θ u (v.map fun x => -x)) := by
  unfold CSpec.powRule
  rw [← fromPolar_neg, ← angle_map_neg, ← add_map_neg, mulZ_map_neg_right, mulZ_map_neg_right, mulZ_map_neg_left,
    mulZ_map_neg_left]
  congr 3
  cases CSpec.mulZ v L <;> simp

/-! ### The rule -/

/-- The argument of an operand, with signed zeros. -/
noncomputable def PowOperand.argVal (z : PowOperand) : Option EReal :=
  if z.negIm then (CSpec.powArg z.negRe (AzComplexBigExpFloat.toCVal z.val)).map fun x => -x else CSpec.powArg z.negRe (AzComplexBigExpFloat.toCVal z.val)

theorem toCVal_conj (w : AzComplexBigExpFloat) : AzComplexBigExpFloat.toCVal w.conj = conjC (AzComplexBigExpFloat.toCVal w) :=
  Prod.ext rfl (toVal_neg w.im)

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem conjRounded_roundCVal (v : CVal) :
    conjRounded (roundCVal pRe pIm mRe (-mIm) v) = roundCVal pRe pIm mRe mIm (conjC v) := by
  unfold roundCVal conjC
  dsimp only
  rw [roundVal_map_neg]
  rfl

/-- **The power with unbounded exponents** follows the rule. -/
theorem powBig_eq (z w : PowOperand) : powBig z w pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm
    (CSpec.powRule (CSpec.lnAbs false (AzComplexBigExpFloat.toCVal z.val)) z.argVal w.val.re.toVal w.val.im.toVal) := by
  unfold powBig PowOperand.argVal
  split_ifs with h
  · rw [powRulePrecRound_eq, conjRounded_roundCVal, powRule_neg, toCVal_conj]
    rfl
  · rw [powRulePrecRound_eq]
    rfl

/-- **`z ^ w`** for all operands: the rule, rounded and fitted. -/
theorem powOperandPrecRound_eq (z w : PowOperand) : powOperandPrecRound z w pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm
        (CSpec.powRule (CSpec.lnAbs false (AzComplexBigExpFloat.toCVal z.val)) z.argVal w.val.re.toVal w.val.im.toVal)) pRe pIm mRe mIm
      (powZeroSigns z w (powBig z w pRe pIm mRe mIm).1).1 (powZeroSigns z w (powBig z w pRe pIm mRe mIm).1).2 := by
  rw [← powBig_eq]
  rfl

theorem powBig_finite {z w : PowOperand} (hz : z.val.isFinite = true) (h0 : toComplex z.val ≠ 0)
    (hw : w.val.isFinite = true) (hn : z.negIm = false) :
    powBig z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z.val ^ toComplex w.val) := by
  unfold powBig
  rw [hn, ite_eq_right Bool.false_ne_true, powRulePrecRound_eq, toCVal_of_isFinite hz, toCVal_of_isFinite hw,
    powRuleAt_ofComplex _ h0]
  rfl

theorem powBig_finite_of_negIm {z w : PowOperand} (hz : z.val.isFinite = true) (h0 : toComplex z.val ≠ 0)
    (hw : w.val.isFinite = true) (hn : z.negIm = true) : powBig z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ((starRingEnd ℂ) (toComplex z.val ^ (starRingEnd ℂ) (toComplex w.val))) := by
  have hc : AzComplexBigExpFloat.toCVal w.val.conj = CVal.ofComplex ((starRingEnd ℂ) (toComplex w.val)) := by
    rw [toCVal_conj, toCVal_of_isFinite hw]
    unfold conjC CVal.ofComplex
    simp
  unfold powBig
  rw [hn, ite_eq_left rfl, powRulePrecRound_eq, toCVal_of_isFinite hz, hc, powRuleAt_ofComplex _ h0,
    conjRounded_roundCVal]
  unfold roundC conjC CVal.ofComplex
  simp

/-- **`z ^ w` is correctly rounded** for finite `z ≠ 0` and `w`, if the imaginary part of `z` is not `−0`. -/
theorem powPrecRound_eq {z w : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0)
    (hw : w.isFinite = true) (hn : z.im.negZero = false) : ∃ s t : Bool, powPrecRound z w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (toComplex z.toBig ^ toComplex w.toBig)) pRe pIm mRe mIm s t := by
  refine ⟨(powZeroSigns (.ofFloat z) (.ofFloat w) (powBig (.ofFloat z) (.ofFloat w) pRe pIm mRe mIm).1).1,
    (powZeroSigns (.ofFloat z) (.ofFloat w) (powBig (.ofFloat z) (.ofFloat w) pRe pIm mRe mIm).1).2, ?_⟩
  unfold powPrecRound powOperandPrecRound
  dsimp only
  rw [powBig_finite pRe pIm mRe mIm (z := .ofFloat z) (w := .ofFloat w) hz h0 hw
    (by simp [PowOperand.negIm, PowOperand.ofFloat, hn])]
  rfl

/-- **`z ^ w` is correctly rounded** for finite `z ≠ 0` and `w`, on the lower side of the branch cut. -/
theorem powPrecRound_eq_of_negZero {z w : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0)
    (hw : w.isFinite = true) (hn : z.im.negZero = true) : ∃ s t : Bool, powPrecRound z w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm
          ((starRingEnd ℂ) (toComplex z.toBig ^ (starRingEnd ℂ) (toComplex w.toBig)))) pRe pIm mRe mIm s t := by
  have hi : z.toBig.im.isZero = true := by
    show z.im.big.isZero = true
    rw [z.im.negZero_zero hn]; rfl
  refine ⟨(powZeroSigns (.ofFloat z) (.ofFloat w) (powBig (.ofFloat z) (.ofFloat w) pRe pIm mRe mIm).1).1,
    (powZeroSigns (.ofFloat z) (.ofFloat w) (powBig (.ofFloat z) (.ofFloat w) pRe pIm mRe mIm).1).2, ?_⟩
  unfold powPrecRound powOperandPrecRound
  dsimp only
  rw [powBig_finite_of_negIm pRe pIm mRe mIm (z := .ofFloat z) (w := .ofFloat w) hz h0 hw
    (by unfold PowOperand.negIm PowOperand.ofFloat; dsimp only; rw [hi, hn]; rfl)]
  rfl

end

end Azurite.AzComplexFloat
