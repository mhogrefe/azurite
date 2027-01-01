/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.ReciprocalGamma
public import Azurite.AzComplexFloat.Equiv.Gamma
public import Azurite.AzComplexBigExpFloat.Equiv.ReciprocalGammaGaussianRat

@[expose] public section

/-!
# The reciprocal of the complex gamma function on `AzComplexFloat`: correctness

* `reciprocalGammaPrecRoundFuel_sound`: off the real axis each part is the fitted correct rounding of that part of
  `CSpec.reciprocalGamma`, or `NaN` if the fuel of its loop runs out.
* `reciprocalGammaPrecRoundFuel_complete`: off the real axis enough fuel gives the fitted correct roundings, unless a part of the exact
  value is a rounding boundary.
* `reciprocalGammaGaussianRatPrecRoundFuel_eq`, `reciprocalGammaGaussianRatPrecRoundFuel_complete`: the same for Gaussian rationals.
* `reciprocalGammaPrecRoundFuel_axis`, `reciprocalGammaAxisRe_eq_or`: on the real axis the real part is the fitted real function, or
  `NaN` if its fuel runs out; the imaginary part is `NaN` or a zero (`reciprocalGammaAxisImF_eq`).

The signs of zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem reciprocalGammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexFloat) : reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm
    = if (z.im.isZero && !z.re.big.isNaN) = true then
        pair (reciprocalGammaAxisRe fuel.1 z.re pRe mRe) (reciprocalGammaAxisImF z.re z.im.signBit)
      else pair (AzFloat.fitRange (reciprocalGammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
        (AzFloat.fitRange (reciprocalGammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit) := by
  unfold reciprocalGammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **Off the real axis each part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem reciprocalGammaPrecRoundFuel_sound (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : z.im.isZero = false) :
    let r := reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm
    ((r.1.re, r.2.1)
        = AzFloat.fitRange (roundVal pRe mRe (CSpec.reciprocalGamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq)) ∧
    ((r.1.im, r.2.2)
        = AzFloat.fitRange (roundVal pIm mIm (CSpec.reciprocalGamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit ∨
      (r.1.im, r.2.2) = (.nan, .eq)) := by
  dsimp only
  rw [reciprocalGammaPrecRoundFuel_eq, ite_eq_right (by simp [hz])]
  constructor
  · rcases reciprocalGammaPart_eq_or false fuel.1 z.toBig pRe mRe with h | h
    · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
    · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
  · rcases reciprocalGammaPart_eq_or true fuel.2 z.toBig pIm mIm with h | h
    · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)
    · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)

/-- **Enough fuel gives the correctly rounded `1/Γ(z)`** off the real axis, unless a part of the exact value is a rounding boundary. -/
theorem reciprocalGammaPrecRoundFuel_complete {z : AzComplexFloat} (hz : z.im.isZero = false)
    (h1 : ∀ v : ℝ, (CSpec.reciprocalGamma (AzComplexBigExpFloat.toCVal z.toBig)).1 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.reciprocalGamma (AzComplexBigExpFloat.toCVal z.toBig)).2 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm
        = pair (AzFloat.fitRange (roundVal pRe mRe (CSpec.reciprocalGamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true)
          (AzFloat.fitRange (roundVal pIm mIm (CSpec.reciprocalGamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm
            z.im.signBit) := by
  obtain ⟨F1, hF1⟩ := (reciprocalGammaPart_zivSpec false).complete z.toBig pRe mRe h1
  obtain ⟨F2, hF2⟩ := (reciprocalGammaPart_zivSpec true).complete z.toBig pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [reciprocalGammaPrecRoundFuel_eq, ite_eq_right (by simp [hz]), hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

omit [NeZero pRe] [NeZero pIm] in
/-- `1/Γ` of a Gaussian rational is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRoundFuel_eq_or`). -/
theorem reciprocalGammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `1/Γ(w)`** for a Gaussian rational `w`, unless a part of the exact value is a rounding
boundary. -/
theorem reciprocalGammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.reciprocalGamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.reciprocalGamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.reciprocalGamma (ratCVal w)).1)
          (roundVal pIm mIm (CSpec.reciprocalGamma (ratCVal w)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm w h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [reciprocalGammaGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

/-- **On the real axis** the parts are those of the real function and a zero. -/
theorem reciprocalGammaPrecRoundFuel_axis (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : z.im.isZero = true)
    (hn : z.re.big.isNaN = false) :
    reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm
      = pair (reciprocalGammaAxisRe fuel.1 z.re pRe mRe) (reciprocalGammaAxisImF z.re z.im.signBit) := by
  rw [reciprocalGammaPrecRoundFuel_eq, ite_eq_left (by simp [hz, hn])]

end

/-- The real part on the real axis is the fitted real function, or `NaN` if the fuel runs out. -/
theorem reciprocalGammaAxisRe_eq_or (fuel : ℕ) (a : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaAxisRe fuel a p mode
        = AzFloat.fitRange (liftVal Spec.reciprocalGamma a.big p mode) p mode (if a.isZero then a.signBit else true) ∨
      reciprocalGammaAxisRe fuel a p mode = (.nan, .eq) := by
  unfold reciprocalGammaAxisRe
  rcases AzBigExpFloat.reciprocalGammaPrecRoundFuel_eq_or fuel a.big p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode (if a.isZero then a.signBit else true)) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode (if a.isZero then a.signBit else true)) h.1)

/-- The imaginary part on the real axis is `NaN` or a zero. -/
theorem reciprocalGammaAxisImF_eq (a : AzFloat) (pos : Bool) :
    reciprocalGammaAxisImF a pos = (.nan, .eq) ∨
      reciprocalGammaAxisImF a pos = (AzFloat.zero (pos == reciprocalGammaIncreasing a), .eq) := by
  unfold reciprocalGammaAxisImF
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Azurite.AzComplexFloat
