/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Digamma
public import Azurite.AzComplexFloat.Equiv.LnGamma
public import Azurite.AzComplexBigExpFloat.Equiv.DigammaGaussianRat

@[expose] public section

/-!
# The complex digamma function on `AzComplexFloat`: correctness

Away from `±0 ± 0i`, each part of `digammaPrecRoundFuel` is the correct rounding of the part of `CSpec.digamma`, fitted into the
exponent range, or `NaN` if the fuel of its loop runs out (`digammaPrecRoundFuel_re`, `digammaPrecRoundFuel_im`); enough fuel gives
the fitted correct roundings unless a part of the exact value is a rounding boundary (`digammaPrecRoundFuel_complete`).
`digammaGaussianRatPrecRoundFuel_eq`, `digammaGaussianRatPrecRoundFuel_complete`: the same for Gaussian rationals.  The value at
`±0 ± 0i` and the signs of zeros are definitions (`digammaPrecRoundFuel_zero`).
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem digammaPrecRoundFuel_eq (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : (z.im.isZero && z.re.isZero) = false) :
    digammaPrecRoundFuel fuel z pRe pIm mRe mIm
      = pair (AzFloat.fitRange (digammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
        (AzFloat.fitRange (digammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit) := by
  unfold digammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right (by simp [hz])]

/-- **At `±0 ± 0i`**: `∓∞ ± 0i`, as `−1/z`. -/
theorem digammaPrecRoundFuel_zero (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : (z.im.isZero && z.re.isZero) = true) :
    digammaPrecRoundFuel fuel z pRe pIm mRe mIm
      = pair (AzFloat.infinity (!z.re.signBit), .eq) (AzFloat.zero z.im.signBit, .eq) := by
  unfold digammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_left hz]

/-- **The real part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem digammaPrecRoundFuel_re (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : (z.im.isZero && z.re.isZero) = false) :
    let r := digammaPrecRoundFuel fuel z pRe pIm mRe mIm
    (r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe (CSpec.digamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq) := by
  dsimp only
  rw [digammaPrecRoundFuel_eq pRe pIm mRe mIm fuel hz]
  rcases digammaPart_eq_or false fuel.1 z.toBig pRe mRe with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)

/-- **The imaginary part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem digammaPrecRoundFuel_im (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : (z.im.isZero && z.re.isZero) = false) :
    let r := digammaPrecRoundFuel fuel z pRe pIm mRe mIm
    (r.1.im, r.2.2)
        = AzFloat.fitRange (roundVal pIm mIm (CSpec.digamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit ∨
      (r.1.im, r.2.2) = (.nan, .eq) := by
  dsimp only
  rw [digammaPrecRoundFuel_eq pRe pIm mRe mIm fuel hz]
  rcases digammaPart_eq_or true fuel.2 z.toBig pIm mIm with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)

/-- **Enough fuel gives the correctly rounded `ψ(z)`** away from `±0 ± 0i`, unless a part of the exact value is a rounding boundary. -/
theorem digammaPrecRoundFuel_complete {z : AzComplexFloat} (hz : (z.im.isZero && z.re.isZero) = false)
    (h1 : ∀ v : ℝ, (CSpec.digamma (AzComplexBigExpFloat.toCVal z.toBig)).1 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.digamma (AzComplexBigExpFloat.toCVal z.toBig)).2 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      digammaPrecRoundFuel fuel z pRe pIm mRe mIm
        = pair (AzFloat.fitRange (roundVal pRe mRe (CSpec.digamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true)
          (AzFloat.fitRange (roundVal pIm mIm (CSpec.digamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit) := by
  obtain ⟨F1, hF1⟩ := digammaPart_complete false z.toBig pRe mRe h1
  obtain ⟨F2, hF2⟩ := digammaPart_complete true z.toBig pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [digammaPrecRoundFuel_eq pRe pIm mRe mIm fuel hz, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

omit [NeZero pRe] [NeZero pIm] in
/-- `ψ` of a Gaussian rational is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.digammaGaussianRatPrecRoundFuel_eq_or`). -/
theorem digammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `ψ(w)`** for a Gaussian rational `w`, unless a part of the exact value is a rounding
boundary. -/
theorem digammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.digamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.digamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.digamma (ratCVal w)).1)
          (roundVal pIm mIm (CSpec.digamma (ratCVal w)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.digammaGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm w h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [digammaGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

end

end Azurite.AzComplexFloat
