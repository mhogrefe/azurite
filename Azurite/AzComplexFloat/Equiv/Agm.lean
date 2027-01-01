/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Agm
public import Azurite.AzComplexFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.Agm

@[expose] public section

/-!
# The complex AGM on `AzComplexFloat`: correctness

* `agmPrecRoundFuel_sound`: for finite `z` and `w` each part is the fitted correct rounding of that part of `cagm`, or of its conjugate if
  the imaginary parts of `z` and `w` are both `−0`; or it is `NaN`, if the fuel runs out.
* `agmPrecRoundFuel_complete`: if the parts are no rounding boundaries, every large enough fuel gives the correct roundings.
* `agmGaussianRatPrecRoundFuel_sound`, `agmGaussianRatPrecRoundFuel_complete`: the same for Gaussian rationals.
* `agmConj_eq`: the conjugate differs from the value only if `w/z` is a negative real number.

The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

/-- The value: `cagm`, or its conjugate if both imaginary parts are `−0`. -/
noncomputable def agmValue (z w : AzComplexFloat) : ℂ :=
  if agmConj z w then (starRingEnd ℂ) (cagm z.toBig.toComplex w.toBig.toComplex) else cagm z.toBig.toComplex w.toBig.toComplex

/-- The conjugate differs from the value only on the cut. -/
theorem agmConj_eq {z w : AzComplexFloat} (h : OffCut z.toBig.toComplex w.toBig.toComplex) :
    agmValue z w = cagm z.toBig.toComplex w.toBig.toComplex := by
  unfold agmValue
  split_ifs with hc
  · unfold agmConj at hc
    rw [Bool.and_eq_true] at hc
    have k : ∀ {x : AzComplexFloat}, x.im.isNegZero = true → (starRingEnd ℂ) x.toBig.toComplex = x.toBig.toComplex := fun {x} hx => by
      have : x.toBig.im = .zero := x.im.negZero_zero hx
      apply Complex.ext
      · rfl
      · rw [Complex.conj_im, toComplex_im, this]; exact neg_zero
    rw [← cagm_conj h, k hc.1, k hc.2]
  · rfl

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem agmPrecRoundFuel_eq (fuel : ℕ × ℕ) (z w : AzComplexFloat) : agmPrecRoundFuel fuel z w pRe pIm mRe mIm
    = pair (AzFloat.fitRange (agmPart false fuel.1 z.toBig w.toBig pRe mRe) pRe mRe (z.re.signBit || w.re.signBit))
      (AzFloat.fitRange (signedBy (agmConj z w) (fun m => agmPart true fuel.2 z.toBig w.toBig pIm m) mIm) pIm mIm
        (z.im.signBit || w.im.signBit)) := by
  unfold agmPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

theorem agmValue_parts (z w : AzComplexFloat) : (agmValue z w).re = (cagm z.toBig.toComplex w.toBig.toComplex).re ∧
    (agmValue z w).im = if agmConj z w then -(cagm z.toBig.toComplex w.toBig.toComplex).im else (cagm z.toBig.toComplex w.toBig.toComplex).im := by
  unfold agmValue
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- **Each part is the fitted correct rounding, or `NaN`** if the fuel runs out. -/
theorem agmPrecRoundFuel_sound (fuel : ℕ × ℕ) {z w : AzComplexFloat} (hz : z.toBig.isFinite = true) (hw : w.toBig.isFinite = true) :
    let r := agmPrecRoundFuel fuel z w pRe pIm mRe mIm
    ((r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe (some (((agmValue z w).re : ℝ) : EReal))) pRe mRe (z.re.signBit || w.re.signBit) ∨
      (r.1.re, r.2.1) = (.nan, .eq)) ∧
    ((r.1.im, r.2.2) = AzFloat.fitRange (roundVal pIm mIm (some (((agmValue z w).im : ℝ) : EReal))) pIm mIm (z.im.signBit || w.im.signBit) ∨
      (r.1.im, r.2.2) = (.nan, .eq)) := by
  dsimp only
  rw [agmPrecRoundFuel_eq, (agmValue_parts z w).1, (agmValue_parts z w).2]
  constructor
  · rcases (agmPart_zivSpec false).sound fuel.1 (z.toBig, w.toBig) pRe mRe with h | h
    · refine Or.inl ?_
      rw [agmVal_finite false hz hw] at h
      exact congrArg (fun r => AzFloat.fitRange r pRe mRe (z.re.signBit || w.re.signBit)) h
    · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe (z.re.signBit || w.re.signBit)) h)
  · have key : signedBy (agmConj z w) (fun m => agmPart true fuel.2 z.toBig w.toBig pIm m) mIm = roundVal pIm mIm (some ((if agmConj z w then
          -(cagm z.toBig.toComplex w.toBig.toComplex).im else (cagm z.toBig.toComplex w.toBig.toComplex).im : ℝ) : EReal)) ∨
        signedBy (agmConj z w) (fun m => agmPart true fuel.2 z.toBig w.toBig pIm m) mIm = (.nan, .eq) := by
      have h := fun m => (agmPart_zivSpec true).sound fuel.2 (z.toBig, w.toBig) pIm m
      rw [agmVal_finite true hz hw] at h
      unfold signedBy negRounded
      cases agmConj z w
      · exact h mIm
      · rcases h (-mIm) with h | h
        · refine Or.inl ?_
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact (congrArg (fun r : AzBigExpFloat × Ordering => (-r.1, r.2.swap)) h).trans (roundVal_neg _ _ _).symm
        · refine Or.inr ?_
          rw [ite_eq_left rfl]
          exact congrArg (fun r : AzBigExpFloat × Ordering => (-r.1, r.2.swap)) h
    rcases key with h | h
    · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm (z.im.signBit || w.im.signBit)) h)
    · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm (z.im.signBit || w.im.signBit)) h)

/-- **Enough fuel gives the correct roundings**, unless a part of the exact value is a rounding boundary. -/
theorem agmPrecRoundFuel_complete {z w : AzComplexFloat} (hz : z.toBig.isFinite = true) (hw : w.toBig.isFinite = true)
    (h1 : (((cagm z.toBig.toComplex w.toBig.toComplex).re : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : (((cagm z.toBig.toComplex w.toBig.toComplex).im : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ, ∀ fuel : ℕ × ℕ, F ≤ fuel.1 → F ≤ fuel.2 → agmPrecRoundFuel fuel z w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (agmValue z w)) pRe pIm mRe mIm (z.re.signBit || w.re.signBit) (z.im.signBit || w.im.signBit) := by
  have hv : ∀ (im : Bool) (p : ℕ), ((partC im (cagm z.toBig.toComplex w.toBig.toComplex) : ℝ) : EReal) ∉ floatSet (p + 1) →
      ∀ v : ℝ, agmVal im (z.toBig, w.toBig) = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1) := fun im p h v hv => by
    rw [agmVal_finite im hz hw, Option.some.injEq] at hv
    rw [← hv]; exact h
  obtain ⟨F₁, k1⟩ := (agmPart_zivSpec false).complete (z.toBig, w.toBig) pRe mRe (hv false pRe h1)
  have k2 := fun m => (agmPart_zivSpec true).complete (z.toBig, w.toBig) pIm m (hv true pIm h2)
  obtain ⟨F₂, k2'⟩ := k2 mIm
  obtain ⟨F₃, k3'⟩ := k2 (-mIm)
  refine ⟨max F₁ (max F₂ F₃), fun fuel g1 g2 => ?_⟩
  have e1 := k1 fuel.1 (by omega)
  have e2 := k2' fuel.2 (by omega)
  have e3 := k3' fuel.2 (by omega)
  rw [agmVal_finite _ hz hw] at e1 e2 e3
  rw [agmPrecRoundFuel_eq, roundC_eq, (agmValue_parts z w).1, (agmValue_parts z w).2]
  have key : signedBy (agmConj z w) (fun m => agmPart true fuel.2 z.toBig w.toBig pIm m) mIm = roundVal pIm mIm (some ((if agmConj z w then
      -(cagm z.toBig.toComplex w.toBig.toComplex).im else (cagm z.toBig.toComplex w.toBig.toComplex).im : ℝ) : EReal)) := by
    unfold signedBy negRounded
    cases agmConj z w
    · exact e2
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      exact (congrArg (fun r : AzBigExpFloat × Ordering => (-r.1, r.2.swap)) e3).trans (roundVal_neg _ _ _).symm
  rw [key]
  exact congrArg (fun r => pair (AzFloat.fitRange r pRe mRe (z.re.signBit || w.re.signBit)) _) e1

/-! ### Gaussian rationals -/

theorem agmGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (u v : AzGaussianRat) : agmGaussianRatPrecRoundFuel fuel u v pRe pIm mRe mIm
    = pair (AzFloat.fitRange (agmRatPart false fuel.1 u v pRe mRe) pRe mRe true)
      (AzFloat.fitRange (agmRatPart true fuel.2 u v pIm mIm) pIm mIm true) := by
  unfold agmGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **Each part is the fitted correct rounding, or `NaN`** if the fuel runs out. -/
theorem agmGaussianRatPrecRoundFuel_sound (fuel : ℕ × ℕ) (u v : AzGaussianRat) :
    let r := agmGaussianRatPrecRoundFuel fuel u v pRe pIm mRe mIm
    ((r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe (some (((cagm u.toComplex v.toComplex).re : ℝ) : EReal))) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq)) ∧
    ((r.1.im, r.2.2) = AzFloat.fitRange (roundVal pIm mIm (some (((cagm u.toComplex v.toComplex).im : ℝ) : EReal))) pIm mIm true ∨
      (r.1.im, r.2.2) = (.nan, .eq)) := by
  dsimp only
  rw [agmGaussianRatPrecRoundFuel_eq]
  exact ⟨((agmRatPart_zivSpec false).sound fuel.1 (u, v) pRe mRe).imp (congrArg fun r => AzFloat.fitRange r pRe mRe true)
      (congrArg fun r => AzFloat.fitRange r pRe mRe true),
    ((agmRatPart_zivSpec true).sound fuel.2 (u, v) pIm mIm).imp (congrArg fun r => AzFloat.fitRange r pIm mIm true)
      (congrArg fun r => AzFloat.fitRange r pIm mIm true)⟩

/-- **Enough fuel gives the correct roundings**, unless a part of the exact value is a rounding boundary. -/
theorem agmGaussianRatPrecRoundFuel_complete (u v : AzGaussianRat)
    (h1 : (((cagm u.toComplex v.toComplex).re : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : (((cagm u.toComplex v.toComplex).im : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ, ∀ fuel : ℕ × ℕ, F ≤ fuel.1 → F ≤ fuel.2 → agmGaussianRatPrecRoundFuel fuel u v pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (cagm u.toComplex v.toComplex)) pRe pIm mRe mIm true true := by
  obtain ⟨F₁, k1⟩ := (agmRatPart_zivSpec false).complete (u, v) pRe mRe (fun x hx => by
    rw [Option.some.injEq] at hx; rw [← hx]; exact h1)
  obtain ⟨F₂, k2⟩ := (agmRatPart_zivSpec true).complete (u, v) pIm mIm (fun x hx => by
    rw [Option.some.injEq] at hx; rw [← hx]; exact h2)
  refine ⟨max F₁ F₂, fun fuel g1 g2 => ?_⟩
  rw [agmGaussianRatPrecRoundFuel_eq, roundC_eq]
  exact congrArg₂ (fun r s => pair (AzFloat.fitRange r pRe mRe true) (AzFloat.fitRange s pIm mIm true)) (k1 fuel.1 (by omega)) (k2 fuel.2 (by omega))

end

end Azurite.AzComplexFloat
