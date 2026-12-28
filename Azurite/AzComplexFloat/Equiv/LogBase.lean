/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.LogBase
public import Azurite.AzComplexFloat.Equiv.InvHyp
public import Azurite.AzComplexBigExpFloat.Equiv.LogBase

@[expose] public section

/-!
# Complex logarithms in a base `β` on `AzComplexFloat`: correctness

* `logIn_eq`: for **all** `z` and every base the parts are the fitted correct roundings of those of `CSpec.logIn`, the imaginary part at the point
  `logUpper z` of the closed upper half-plane, with the opposite sign if the imaginary part of `z` is negative or `−0`.
* `logIn_eq_roundC`, `logInP1_eq_roundC`: for a finite `z` that is no zero of the argument, and not on the lower side of the cut, the results are the
  fitted correct roundings of `Complex.log z/ln β` and `Complex.log (1 + z)/ln β`.
* `logInRat_fit_eq`: the same for Gaussian rationals.

The named functions are instances of `logIn` and of the functions of `AzComplexBigExpFloat/LogBase.lean`.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) {B : LogBaseKind}

/-- **All operands.** -/
theorem logIn_eq (hB : B.ok = true) (plus : Bool) (z : AzComplexFloat) : logIn B plus z pRe pIm mRe mIm
    = pair (AzFloat.fitRange (roundVal pRe mRe (CSpec.logIn (Real.log B.val) plus z.toBig.toCVal).1) pRe mRe
        ((!(plus && z.isZero) || z.re.signBit) != B.below))
      (AzFloat.fitRange (roundVal pIm mIm (if !z.im.signBit then (CSpec.logIn (Real.log B.val) plus (logUpper plus z).toCVal).2.map fun v => -v
        else (CSpec.logIn (Real.log B.val) plus (logUpper plus z).toCVal).2)) pIm mIm (z.im.signBit != B.below)) := by
  unfold logIn
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), logInRe_eq pRe mRe hB]
  unfold signedBy negRounded
  split_ifs
  · rw [logInIm_eq pIm (-mIm) hB, roundVal_map_neg]
  · rw [logInIm_eq pIm mIm hB]

/-- The angle, from that in the upper half-plane. -/
theorem arg_abs (x y : ℝ) : (if y < 0 then -Complex.arg ⟨x, |y|⟩ else Complex.arg ⟨x, |y|⟩) = Complex.arg ⟨x, y⟩ := by
  split_ifs with hy
  · have e : (⟨x, |y|⟩ : ℂ) = (starRingEnd ℂ) ⟨x, y⟩ := by rw [abs_of_neg hy]; rfl
    rw [e, Complex.arg_conj, ite_eq_right, neg_neg]
    intro h'
    exact hy.ne (Complex.arg_eq_pi_iff.mp h').2
  · rw [abs_of_nonneg (not_lt.mp hy)]

theorem signBit_of_im {y : AzFloat} (hf : y.big.isFinite = true) (hn : y.isNegZero = false) : (!y.signBit) = true ↔ fval y.big < 0 := by
  rw [← isNegative_finite hf]
  unfold AzFloat.signBit AzFloat.signBit?
  have hn' : y.negZero = false := hn
  cases h : y.big with
  | nan => rw [h] at hf; simp [AzBigExpFloat.isFinite] at hf
  | infinity s => rw [h] at hf; simp [AzBigExpFloat.isFinite] at hf
  | zero => simp [hn', AzBigExpFloat.isNegative]
  | finite s e q m hv => cases s <;> simp [AzBigExpFloat.isNegative]

/-- The parts of `CSpec.logIn` at a finite number whose shifted value `c = z` or `1 + z` is not `0`. -/
theorem logIn_finite (plus : Bool) {z : AzComplexBigExpFloat} (hz : z.isFinite = true) {lb : ℝ} :
    (CSpec.logIn lb plus z.toCVal).2 = some ((Complex.arg (if plus then 1 + z.toComplex else z.toComplex) / lb : ℝ) : EReal) := by
  unfold CSpec.logIn argVal
  rw [toCVal_of_isFinite hz]
  cases plus
  · simp only [Bool.false_eq_true, ↓reduceIte, CSpec.ln, CSpec.bind₂, CVal.ofComplex, Option.bind_some, Spec.atan2_coe_coe, Option.map_some, EReal.coe_div]
  · simp only [↓reduceIte, CSpec.lnP1]
    rw [ite_eq_left (CSpec.isFin_ofComplex _), CSpec.val_ofComplex, Option.map_some, EReal.coe_div]

variable {z : AzComplexFloat}

theorem logIn_aux (hB : B.ok = true) (plus : Bool) (hz : z.toBig.isFinite = true) (h0 : (if plus then 1 + z.toBig.toComplex else z.toBig.toComplex) ≠ 0)
    (hn : z.im.isNegZero = false) : logIn B plus z pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.logIn B plus z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm ((!(plus && z.isZero) || z.re.signBit) != B.below)
        (z.im.signBit != B.below) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z.toBig).mp hz
  have h1' : z.re.big.isFinite = true := h1
  have h2' : z.im.big.isFinite = true := h2
  have ha := toVal_abs_of_isFinite h2'
  have hs := signBit_of_im h2' hn
  rw [logIn_eq pRe pIm mRe mIm hB, AzComplexBigExpFloat.logIn_eq pRe pIm mRe mIm hB]
  -- the point in the upper half-plane
  have hu : (logUpper plus z).isFinite = true ∧ ((logUpper plus z).re = z.re.big ∨ (plus = false ∧ fval z.re.big = 0 ∧ fval z.im.big = 0)) := by
    unfold logUpper
    constructor
    · rw [isFinite_iff]
      refine ⟨?_, isFinite_of_toVal_coe ha⟩
      dsimp only
      split_ifs
      · exact isFinite_of_toVal_coe (toVal_neg_of_coe toVal_one')
      · exact h1'
    · dsimp only
      split_ifs with hc
      · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
        refine Or.inr ⟨hc.1.1, ?_, ?_⟩
        · rw [z.re.negZero_zero hc.2]; rfl
        · rw [fval_isZero (show z.im.big.isZero = true from hc.1.2)]; rfl
      · exact Or.inl rfl
  obtain ⟨u1, u2⟩ := hu
  have u2 : (logUpper plus z).re = z.re.big := by
    rcases u2 with h | ⟨rfl, h3, h4⟩
    · exact h
    · refine absurd ?_ h0
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Complex.ext h3 h4
  have e1 : (logUpper plus z).toComplex = ⟨fval z.re.big, |fval z.im.big|⟩ :=
    Complex.ext (congrArg fval u2) (fval_of_toVal_coe ha)
  unfold liftC roundCVal fitC
  congr 1
  rw [logIn_finite plus u1, logIn_finite plus hz, e1]
  congr 2
  -- `x` is the real part of `z` or of `1 + z`
  have key : ∀ x : ℝ, (if (!z.im.signBit) = true then -(Complex.arg ⟨x, |fval z.im.big|⟩ / Real.log B.val)
      else Complex.arg ⟨x, |fval z.im.big|⟩ / Real.log B.val) = Complex.arg ⟨x, fval z.im.big⟩ / Real.log B.val := fun x => by
    by_cases hy : fval z.im.big < 0
    · have := arg_abs x (fval z.im.big)
      rw [ite_eq_left hy] at this
      rw [ite_eq_left (hs.mpr hy), ← this, neg_div]
    · rw [ite_eq_right (fun h => hy (hs.mp h)), abs_of_nonneg (not_lt.mp hy)]
  have fin : ∀ (c : ℝ → ℂ) (x : ℝ), (∀ y, c y = ⟨x, y⟩) → (if (!z.im.signBit) = true
      then (some ((Complex.arg (c |fval z.im.big|) / Real.log B.val : ℝ) : EReal)).map fun v => -v
      else some ((Complex.arg (c |fval z.im.big|) / Real.log B.val : ℝ) : EReal))
        = some ((Complex.arg (c (fval z.im.big)) / Real.log B.val : ℝ) : EReal) := fun c x hc => by
    rw [hc, hc, ← key x]
    split_ifs
    · rw [Option.map_some, ← EReal.coe_neg]
    · rfl
  cases plus
  · exact congrArg (roundVal pIm mIm) (fin (fun y => ⟨fval z.re.big, y⟩) (fval z.re.big) fun y => rfl)
  · exact congrArg (roundVal pIm mIm) (fin (fun y => 1 + ⟨fval z.re.big, y⟩) (1 + fval z.re.big) fun y => by apply Complex.ext <;> simp)

/-- **`log_β z` is correctly rounded** for a finite `z ≠ 0` with an imaginary part that is not `−0`. -/
theorem logIn_eq_roundC (hB : B.ok = true) (hz : z.toBig.isFinite = true) (h0 : z.toBig.toComplex ≠ 0) (hn : z.im.isNegZero = false) :
    logIn B false z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (Complex.log z.toBig.toComplex / Real.log B.val)) pRe pIm mRe mIm (!B.below)
      (z.im.signBit != B.below) := by
  rw [logIn_aux pRe pIm mRe mIm hB false hz h0 hn, AzComplexBigExpFloat.logIn_eq_roundC pRe pIm mRe mIm hB hz h0]
  simp

/-- **`log_β (1 + z)` is correctly rounded** for a finite `z ≠ −1` with an imaginary part that is not `−0`. -/
theorem logInP1_eq_roundC (hB : B.ok = true) (hz : z.toBig.isFinite = true) (h0 : 1 + z.toBig.toComplex ≠ 0) (hn : z.im.isNegZero = false) :
    logIn B true z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (Complex.log (1 + z.toBig.toComplex) / Real.log B.val)) pRe pIm mRe mIm
      ((!z.isZero || z.re.signBit) != B.below) (z.im.signBit != B.below) := by
  rw [logIn_aux pRe pIm mRe mIm hB true hz h0 hn, AzComplexBigExpFloat.logInP1_eq_roundC pRe pIm mRe mIm hB hz h0, Bool.true_and]

/-- **`log_β w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem logInRat_fit_eq (hB : B.ok = true) {w : AzGaussianRat} (hw : w ≠ 0) : fitC (logInRat B w pRe pIm mRe mIm) pRe pIm mRe mIm true true
    = fitC (roundC pRe pIm mRe mIm (Complex.log w.toComplex / Real.log B.val)) pRe pIm mRe mIm true true := by
  rw [logInRat_eq_roundC pRe pIm mRe mIm hB hw]

end

end Azurite.AzComplexFloat
