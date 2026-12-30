/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.LnBeta
public import Azurite.AzComplexBigExpFloat.Equiv.LnBetaGaussianRat

@[expose] public section

/-!
# The logarithm of the complex Beta function on `AzComplexFloat`: correctness

Each part of `lnBetaPrecRoundFuel` is the correct rounding of the part of `CSpec.lnBeta`, fitted into the exponent range, or `NaN` if
the fuel of its loop runs out (`lnBetaPrecRoundFuel_re`, `lnBetaPrecRoundFuel_im`); enough fuel gives the fitted correct roundings
unless a part of the exact value is a rounding boundary (`lnBetaPrecRoundFuel_complete`).  The same for `ln |B|`
(`lnAbsBetaPrecRoundFuel_eq_or`, `lnAbsBetaPrecRoundFuel_complete`), and for the variants with Gaussian rationals.  The signs of zeros
are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem lnBetaPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzComplexFloat) :
    lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (AzFloat.fitRange (lnBetaPart false fuel.1 a.toBig b.toBig pRe mRe) pRe mRe true)
        (AzFloat.fitRange (lnBetaPart true fuel.2 a.toBig b.toBig pIm mIm) pIm mIm (a.im.signBit || b.im.signBit)) := by
  unfold lnBetaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **The real part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem lnBetaPrecRoundFuel_re (fuel : ℕ × ℕ) (a b : AzComplexFloat) :
    let r := lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm
    (r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe
        (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq) := by
  dsimp only
  rw [lnBetaPrecRoundFuel_eq]
  rcases lnBetaPart_eq_or false fuel.1 a.toBig b.toBig pRe mRe with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)

/-- **The imaginary part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem lnBetaPrecRoundFuel_im (fuel : ℕ × ℕ) (a b : AzComplexFloat) :
    let r := lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm
    (r.1.im, r.2.2) = AzFloat.fitRange (roundVal pIm mIm
        (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).2) pIm mIm
          (a.im.signBit || b.im.signBit) ∨
      (r.1.im, r.2.2) = (.nan, .eq) := by
  dsimp only
  rw [lnBetaPrecRoundFuel_eq]
  rcases lnBetaPart_eq_or true fuel.2 a.toBig b.toBig pIm mIm with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm (a.im.signBit || b.im.signBit)) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm (a.im.signBit || b.im.signBit)) h)

/-- **Enough fuel gives the correctly rounded `ln B(a, b)`**, unless a part of the exact value is a rounding boundary. -/
theorem lnBetaPrecRoundFuel_complete (a b : AzComplexFloat)
    (h1 : ∀ t : ℝ, (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).2 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnBetaPrecRoundFuel fuel a b pRe pIm mRe mIm
        = pair (AzFloat.fitRange (roundVal pRe mRe
            (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1) pRe mRe true)
          (AzFloat.fitRange (roundVal pIm mIm
            (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).2) pIm mIm
              (a.im.signBit || b.im.signBit)) := by
  obtain ⟨F1, hF1⟩ := lnBetaPart_complete false a.toBig b.toBig pRe mRe h1
  obtain ⟨F2, hF2⟩ := lnBetaPart_complete true a.toBig b.toBig pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnBetaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

omit [NeZero pRe] [NeZero pIm] in
/-- `ln B` of two Gaussian rationals is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.lnBetaGaussianRatPrecRoundFuel_eq_or`). -/
theorem lnBetaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzGaussianRat) :
    lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `ln B(a, b)`** for Gaussian rationals, unless a part of the exact value is a rounding
boundary. -/
theorem lnBetaGaussianRatPrecRoundFuel_complete (a b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.lnBeta (ratCVal a) (ratCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.lnBeta (ratCVal a) (ratCVal b)).1)
          (roundVal pIm mIm (CSpec.lnBeta (ratCVal a) (ratCVal b)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnBetaGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm a b h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [lnBetaGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

omit [NeZero pRe] [NeZero pIm] in
/-- `ln B` of a float and a Gaussian rational is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRoundFuel_eq_or`). -/
theorem lnBetaFloatGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a : AzComplexFloat) (b : AzGaussianRat) :
    lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRoundFuel fuel a.toBig b pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `ln B(a, b)`** for a float and a Gaussian rational, unless a part of the exact value is a
rounding boundary. -/
theorem lnBetaFloatGaussianRatPrecRoundFuel_complete (a : AzComplexFloat) (b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).2 = some (t : EReal) →
      ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1)
          (roundVal pIm mIm (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm a.toBig b h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [lnBetaFloatGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

end

/-! ### `ln |B|`: the fitted correct rounding of the real part, or `NaN` if the fuel runs out -/

theorem lnAbsBetaPrecRoundFuel_eq_or (fuel : ℕ) (a b : AzComplexFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsBetaPrecRoundFuel fuel a b p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1) p mode true ∨
      lnAbsBetaPrecRoundFuel fuel a b p mode = (.nan, .eq) := by
  unfold lnAbsBetaPrecRoundFuel
  rcases AzComplexBigExpFloat.lnAbsBetaPrecRoundFuel_eq_or fuel a.toBig b.toBig p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode true) h)

theorem lnAbsBetaPrecRoundFuel_complete (a b : AzComplexFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ t : ℝ, (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnAbsBetaPrecRoundFuel fuel a b p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (AzComplexBigExpFloat.toCVal b.toBig)).1) p mode true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnAbsBetaPrecRoundFuel_complete a.toBig b.toBig p mode h
  exact ⟨F, fun fuel hfuel => by unfold lnAbsBetaPrecRoundFuel; rw [hF fuel hfuel]⟩

theorem lnAbsBetaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnBeta (ratCVal a) (ratCVal b)).1) p mode true ∨
      lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode = (.nan, .eq) := by
  unfold lnAbsBetaGaussianRatPrecRoundFuel
  rcases AzComplexBigExpFloat.lnAbsBetaGaussianRatPrecRoundFuel_eq_or fuel a b p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode true) h)

theorem lnAbsBetaGaussianRatPrecRoundFuel_complete (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ t : ℝ, (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnBeta (ratCVal a) (ratCVal b)).1) p mode true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnAbsBetaGaussianRatPrecRoundFuel_complete a b p mode h
  exact ⟨F, fun fuel hfuel => by unfold lnAbsBetaGaussianRatPrecRoundFuel; rw [hF fuel hfuel]⟩

theorem lnAbsBetaFloatGaussianRatPrecRoundFuel_eq_or (fuel : ℕ) (a : AzComplexFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a b p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1) p mode true ∨
      lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a b p mode = (.nan, .eq) := by
  unfold lnAbsBetaFloatGaussianRatPrecRoundFuel
  rcases AzComplexBigExpFloat.lnAbsBetaFloatGaussianRatPrecRoundFuel_eq_or fuel a.toBig b p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode true) h)

theorem lnAbsBetaFloatGaussianRatPrecRoundFuel_complete (a : AzComplexFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ t : ℝ, (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a b p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnBeta (AzComplexBigExpFloat.toCVal a.toBig) (ratCVal b)).1) p mode true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnAbsBetaFloatGaussianRatPrecRoundFuel_complete a.toBig b p mode h
  exact ⟨F, fun fuel hfuel => by unfold lnAbsBetaFloatGaussianRatPrecRoundFuel; rw [hF fuel hfuel]⟩

end Azurite.AzComplexFloat
