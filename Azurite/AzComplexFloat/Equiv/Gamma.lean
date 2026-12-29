/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Gamma
public import Azurite.AzComplexFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.Gamma
public import Azurite.AzComplexBigExpFloat.Equiv.GammaGaussianRat

@[expose] public section

/-!
# The complex gamma function on `AzComplexFloat`: correctness

* `gammaPrecRoundFuel_sound`: off the real axis each part is the fitted correct rounding of that part of `CSpec.gamma`, or `NaN` if
  the fuel of its loop runs out.
* `gammaPrecRoundFuel_complete`: off the real axis enough fuel gives the fitted correct roundings, unless a part of the exact value
  is a rounding boundary.
* `gammaGaussianRatPrecRoundFuel_eq`, `gammaGaussianRatPrecRoundFuel_complete`: the same for Gaussian rationals.
* `gammaPrecRoundFuel_axis`, `gammaAxisRe_eq_or`, `gammaAxisRe_zero`: on the real axis the real part is the fitted real function, or
  `NaN` if its fuel runs out, and `±∞` at `±0`; the imaginary part is `NaN` or a zero.

The signs of zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem gammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexFloat) : gammaPrecRoundFuel fuel z pRe pIm mRe mIm
    = if (z.im.isZero && !z.re.big.isNaN) = true then pair (gammaAxisRe fuel.1 z.re pRe mRe) (gammaAxisImF z.re z.im.signBit)
      else pair (AzFloat.fitRange (gammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
        (AzFloat.fitRange (gammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit) := by
  unfold gammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **Off the real axis each part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem gammaPrecRoundFuel_sound (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : z.im.isZero = false) :
    let r := gammaPrecRoundFuel fuel z pRe pIm mRe mIm
    ((r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe (CSpec.gamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq)) ∧
    ((r.1.im, r.2.2) = AzFloat.fitRange (roundVal pIm mIm (CSpec.gamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit ∨
      (r.1.im, r.2.2) = (.nan, .eq)) := by
  dsimp only
  rw [gammaPrecRoundFuel_eq, ite_eq_right (by simp [hz])]
  constructor
  · rcases gammaPart_eq_or false fuel.1 z.toBig pRe mRe with h | h
    · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
    · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
  · rcases gammaPart_eq_or true fuel.2 z.toBig pIm mIm with h | h
    · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)
    · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)

/-- **Enough fuel gives the correctly rounded `Γ(z)`** off the real axis, unless a part of the exact value is a rounding boundary. -/
theorem gammaPrecRoundFuel_complete {z : AzComplexFloat} (hz : z.im.isZero = false)
    (h1 : ∀ v : ℝ, (CSpec.gamma (AzComplexBigExpFloat.toCVal z.toBig)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.gamma (AzComplexBigExpFloat.toCVal z.toBig)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      gammaPrecRoundFuel fuel z pRe pIm mRe mIm
        = pair (AzFloat.fitRange (roundVal pRe mRe (CSpec.gamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true)
          (AzFloat.fitRange (roundVal pIm mIm (CSpec.gamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit) := by
  obtain ⟨F1, hF1⟩ := (gammaPart_zivSpec false).complete z.toBig pRe mRe h1
  obtain ⟨F2, hF2⟩ := (gammaPart_zivSpec true).complete z.toBig pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [gammaPrecRoundFuel_eq, ite_eq_right (by simp [hz]), hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

omit [NeZero pRe] [NeZero pIm] in
/-- `Γ` of a Gaussian rational is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.gammaGaussianRatPrecRoundFuel_eq_or`). -/
theorem gammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `Γ(w)`** for a Gaussian rational `w`, unless a part of the exact value is a rounding
boundary. -/
theorem gammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.gamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.gamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.gamma (ratCVal w)).1) (roundVal pIm mIm (CSpec.gamma (ratCVal w)).2))
          pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.gammaGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm w h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [gammaGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

/-- **On the real axis** the parts are those of the real function and a zero. -/
theorem gammaPrecRoundFuel_axis (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : z.im.isZero = true) (hn : z.re.big.isNaN = false) :
    gammaPrecRoundFuel fuel z pRe pIm mRe mIm = pair (gammaAxisRe fuel.1 z.re pRe mRe) (gammaAxisImF z.re z.im.signBit) := by
  rw [gammaPrecRoundFuel_eq, ite_eq_left (by simp [hz, hn])]

end

/-- The real part on the real axis is the fitted real function, or `NaN` if the fuel runs out. -/
theorem gammaAxisRe_eq_or (fuel : ℕ) {a : AzFloat} (ha : a.isZero = false) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaAxisRe fuel a p mode = AzFloat.fitRange (liftVal Spec.gamma a.big p mode) p mode true ∨
      gammaAxisRe fuel a p mode = (.nan, .eq) := by
  unfold gammaAxisRe
  rw [ite_eq_right (by simp [ha])]
  rcases AzBigExpFloat.gammaPrecRoundFuel_eq_or fuel a.big p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode true) h.1)

/-- `Γ(±0)` has the real part `±∞`. -/
theorem gammaAxisRe_zero (fuel : ℕ) {a : AzFloat} (ha : a.isZero = true) (p : ℕ) (mode : RoundingMode) :
    gammaAxisRe fuel a p mode = (AzFloat.infinity a.signBit, .eq) := by
  unfold gammaAxisRe
  rw [ite_eq_left ha]

/-- The imaginary part on the real axis is `NaN` or a zero. -/
theorem gammaAxisImF_eq (a : AzFloat) (pos : Bool) :
    gammaAxisImF a pos = (.nan, .eq) ∨ gammaAxisImF a pos = (AzFloat.zero (pos != gammaDecreasing a), .eq) := by
  unfold gammaAxisImF
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Azurite.AzComplexFloat
