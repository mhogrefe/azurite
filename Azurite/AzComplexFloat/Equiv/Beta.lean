/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Beta
public import Azurite.AzComplexBigExpFloat.Equiv.BetaGaussianRat

@[expose] public section

/-!
# The complex Beta function on `AzComplexFloat`: correctness

Each part of `betaPrecRoundFuel` is the correct rounding of the part of `CSpec.beta`, fitted into the exponent range, or `NaN` if the
fuel of its loop runs out (`betaPrecRoundFuel_re`, `betaPrecRoundFuel_im`); enough fuel gives the fitted correct roundings unless a
part of the exact value is a rounding boundary (`betaPrecRoundFuel_complete`).  The same for Gaussian rationals
(`betaGaussianRatPrecRoundFuel_eq`, `betaGaussianRatPrecRoundFuel_complete`) and for a float and a Gaussian rational
(`betaFloatGaussianRatPrecRoundFuel_eq`, `betaFloatGaussianRatPrecRoundFuel_complete`).  The signs of zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem betaPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzComplexFloat) :
    betaPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (AzFloat.fitRange (betaPart false fuel.1 a.toBig b.toBig pRe mRe) pRe mRe true)
        (AzFloat.fitRange (betaPart true fuel.2 a.toBig b.toBig pIm mIm) pIm mIm (a.im.signBit || b.im.signBit)) := by
  unfold betaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **The real part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem betaPrecRoundFuel_re (fuel : ℕ × ℕ) (a b : AzComplexFloat) :
    let r := betaPrecRoundFuel fuel a b pRe pIm mRe mIm
    (r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe
        (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq) := by
  dsimp only
  rw [betaPrecRoundFuel_eq]
  rcases betaPart_eq_or false fuel.1 a.toBig b.toBig pRe mRe with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)

/-- **The imaginary part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem betaPrecRoundFuel_im (fuel : ℕ × ℕ) (a b : AzComplexFloat) :
    let r := betaPrecRoundFuel fuel a b pRe pIm mRe mIm
    (r.1.im, r.2.2) = AzFloat.fitRange (roundVal pIm mIm
        (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).2) pIm mIm
          (a.im.signBit || b.im.signBit) ∨
      (r.1.im, r.2.2) = (.nan, .eq) := by
  dsimp only
  rw [betaPrecRoundFuel_eq]
  rcases betaPart_eq_or true fuel.2 a.toBig b.toBig pIm mIm with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm (a.im.signBit || b.im.signBit)) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm (a.im.signBit || b.im.signBit)) h)

/-- **Enough fuel gives the correctly rounded `B(a, b)`**, unless a part of the exact value is a rounding boundary. -/
theorem betaPrecRoundFuel_complete (a b : AzComplexFloat)
    (h1 : ∀ t : ℝ, (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).2 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      betaPrecRoundFuel fuel a b pRe pIm mRe mIm
        = pair (AzFloat.fitRange (roundVal pRe mRe
            (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1) pRe mRe true)
          (AzFloat.fitRange (roundVal pIm mIm
            (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).2) pIm mIm
              (a.im.signBit || b.im.signBit)) := by
  obtain ⟨F1, hF1⟩ := betaPart_complete false a.toBig b.toBig pRe mRe h1
  obtain ⟨F2, hF2⟩ := betaPart_complete true a.toBig b.toBig pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [betaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

omit [NeZero pRe] [NeZero pIm] in
/-- `B` of two Gaussian rationals is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.betaGaussianRatPrecRoundFuel_eq_or`). -/
theorem betaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzGaussianRat) :
    betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `B(a, b)`** for Gaussian rationals, unless a part of the exact value is a rounding
boundary. -/
theorem betaGaussianRatPrecRoundFuel_complete (a b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.beta (ratCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.beta (ratCVal a) (ratCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.beta (ratCVal a) (ratCVal b)).1)
          (roundVal pIm mIm (CSpec.beta (ratCVal a) (ratCVal b)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.betaGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm a b h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [betaGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

omit [NeZero pRe] [NeZero pIm] in
/-- `B` of a float and a Gaussian rational is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.betaFloatGaussianRatPrecRoundFuel_eq_or`). -/
theorem betaFloatGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a : AzComplexFloat) (b : AzGaussianRat) :
    betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.betaFloatGaussianRatPrecRoundFuel fuel a.toBig b pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `B(a, b)`** for a float and a Gaussian rational, unless a part of the exact value is a
rounding boundary. -/
theorem betaFloatGaussianRatPrecRoundFuel_complete (a : AzComplexFloat) (b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).2 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1)
          (roundVal pIm mIm (CSpec.beta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.betaFloatGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm a.toBig b h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [betaFloatGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

end

end Azurite.AzComplexFloat
