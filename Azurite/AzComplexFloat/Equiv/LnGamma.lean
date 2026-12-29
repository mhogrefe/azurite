/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.LnGamma
public import Azurite.AzComplexBigExpFloat.Equiv.LnGammaGaussianRat

@[expose] public section

/-!
# The logarithm of the complex gamma function on `AzComplexFloat`: correctness

* `lnGammaPrecRoundFuel_re`: the real part is the fitted correct rounding of the real part of `CSpec.lnGamma`, or `NaN` if the fuel
  of its loop runs out; so is `lnAbsGammaPrecRoundFuel` (`lnAbsGammaPrecRoundFuel_eq_or`).
* `lnGammaPrecRoundFuel_im`: off the real axis, the same for the imaginary part.
* `lnGammaPrecRoundFuel_complete`, `lnAbsGammaPrecRoundFuel_complete`: enough fuel gives the fitted correct roundings, unless a part
  of the exact value is a rounding boundary.
* `lnGammaPrecRoundFuel_im_axis`: on the real axis the imaginary part is `lnGammaAxisImF`, with no fuel;
  `lnGammaAxisImF_eq_of_neg`: between two poles it is the fitted correct rounding of `π ⌊x⌋` above the axis and of `−π ⌊x⌋` below it.
* `lnGammaGaussianRatPrecRoundFuel_eq`, `lnGammaGaussianRatPrecRoundFuel_complete`, `lnAbsGammaGaussianRatPrecRoundFuel_eq_or`,
  `lnAbsGammaGaussianRatPrecRoundFuel_complete`: the same for Gaussian rationals.

The signs of zeros and the values at `±0 ± 0i` are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem lnGammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexFloat) : lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm
    = pair (AzFloat.fitRange (lnGammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
      (if (z.im.isZero && !z.re.big.isNaN) = true then lnGammaAxisImF z.re z.im.signBit pIm mIm
        else AzFloat.fitRange (lnGammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit) := by
  unfold lnGammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **The real part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem lnGammaPrecRoundFuel_re (fuel : ℕ × ℕ) (z : AzComplexFloat) :
    let r := lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm
    (r.1.re, r.2.1) = AzFloat.fitRange (roundVal pRe mRe (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true ∨
      (r.1.re, r.2.1) = (.nan, .eq) := by
  dsimp only
  rw [lnGammaPrecRoundFuel_eq]
  rcases lnGammaPart_eq_or false fuel.1 z.toBig pRe mRe with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pRe mRe true) h)

/-- **Off the real axis the imaginary part is the fitted correct rounding, or `NaN`** if its fuel runs out. -/
theorem lnGammaPrecRoundFuel_im (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : z.im.isZero = false) :
    let r := lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm
    (r.1.im, r.2.2)
        = AzFloat.fitRange (roundVal pIm mIm (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit ∨
      (r.1.im, r.2.2) = (.nan, .eq) := by
  dsimp only
  rw [lnGammaPrecRoundFuel_eq, ite_eq_right (by simp [hz])]
  rcases lnGammaPart_eq_or true fuel.2 z.toBig pIm mIm with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r pIm mIm z.im.signBit) h)

/-- **Enough fuel gives the correctly rounded `ln Γ(z)`** off the real axis, unless a part of the exact value is a rounding boundary. -/
theorem lnGammaPrecRoundFuel_complete {z : AzComplexFloat} (hz : z.im.isZero = false)
    (h1 : ∀ v : ℝ, (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).1 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).2 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm
        = pair (AzFloat.fitRange (roundVal pRe mRe (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).1) pRe mRe true)
          (AzFloat.fitRange (roundVal pIm mIm (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).2) pIm mIm z.im.signBit) := by
  obtain ⟨F1, hF1⟩ := (lnGammaPart_zivSpec false).complete z.toBig pRe mRe h1
  obtain ⟨F2, hF2⟩ := (lnGammaPart_zivSpec true).complete z.toBig pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnGammaPrecRoundFuel_eq, ite_eq_right (by simp [hz]), hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

/-- **On the real axis** the imaginary part is `lnGammaAxisImF`, at every fuel. -/
theorem lnGammaPrecRoundFuel_im_axis (fuel : ℕ × ℕ) {z : AzComplexFloat} (hz : z.im.isZero = true) (hn : z.re.big.isNaN = false) :
    let r := lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm
    (r.1.im, r.2.2) = lnGammaAxisImF z.re z.im.signBit pIm mIm := by
  dsimp only
  rw [lnGammaPrecRoundFuel_eq, ite_eq_left (by simp [hz, hn])]
  rfl

end

/-- **Between two poles** the imaginary part on the real axis is the fitted correct rounding of `π ⌊x⌋` above the axis and of
`−π ⌊x⌋` below it. -/
theorem lnGammaAxisImF_eq_of_neg {a : AzFloat} {xv : ℝ} (hx : a.big.toVal = some (xv : EReal)) (hneg : xv < 0)
    (hint : ¬ ∃ k : ℤ, xv = k) (pos : Bool) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaAxisImF a pos p mode
      = AzFloat.fitRange (roundVal p mode (some (((if pos then Real.pi * ⌊xv⌋ else -(Real.pi * ⌊xv⌋)) : ℝ) : EReal))) p mode true := by
  have h0 : a.isZero = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := (isZero_iff_toVal a.big).mp h
    rw [hx, Option.some.injEq] at this
    exact hneg.ne (by exact_mod_cast this)
  have hlt : AzBigExpFloat.lt .zero a.big = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact absurd ((lt_eq_true_iff toVal_zero_real hx).mp h) (not_lt.mpr hneg.le)
  have hfin : a.big.isFinite = true := isFinite_of_toVal_coe hx
  have hni : AzBigExpFloat.isInteger a.big = false := by
    rw [Bool.eq_false_iff]
    exact fun h => hint ((isInteger_iff_of_toVal hx).mp h)
  unfold lnGammaAxisImF
  rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [hlt]), ite_eq_left (by simp [hfin, hni]), piIntPrecRound_eq]
  have hfl := floor_eq_trunc_sub_one hx hneg hint
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [AzInt.toInt_neg, ← hfl]
    push_cast
    rw [mul_neg]
  · simp only [↓reduceIte]
    rw [← hfl]

/-- **`ln |Γ(z)|` with explicit fuel** is the fitted correct rounding of the real part of `CSpec.lnGamma`, or `NaN` if the fuel runs
out. -/
theorem lnAbsGammaPrecRoundFuel_eq_or (fuel : ℕ) (z : AzComplexFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsGammaPrecRoundFuel fuel z p mode
        = AzFloat.fitRange (roundVal p mode (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).1) p mode true ∨
      lnAbsGammaPrecRoundFuel fuel z p mode = (.nan, .eq) := by
  unfold lnAbsGammaPrecRoundFuel
  rcases AzComplexBigExpFloat.lnAbsGammaPrecRoundFuel_eq_or fuel z.toBig p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode true) h)

/-- **Enough fuel gives the correctly rounded `ln |Γ(z)|`**, unless the exact value is a rounding boundary. -/
theorem lnAbsGammaPrecRoundFuel_complete (z : AzComplexFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ v : ℝ, (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).1 = some (v : EReal) →
      ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnAbsGammaPrecRoundFuel fuel z p mode
      = AzFloat.fitRange (roundVal p mode (CSpec.lnGamma (AzComplexBigExpFloat.toCVal z.toBig)).1) p mode true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnAbsGammaPrecRoundFuel_complete z.toBig p mode h
  exact ⟨F, fun fuel hfuel => by unfold lnAbsGammaPrecRoundFuel; rw [hF fuel hfuel]⟩

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

omit [NeZero pRe] [NeZero pIm] in
/-- `ln Γ` of a Gaussian rational is the fitted function of `AzComplexBigExpFloat`, whose parts are correctly rounded or `NaN`
(`AzComplexBigExpFloat.lnGammaGaussianRatPrecRoundFuel_eq_or`). -/
theorem lnGammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true := rfl

/-- **Enough fuel gives the correctly rounded `ln Γ(w)`** for a Gaussian rational `w`, unless a part of the exact value is a rounding
boundary. -/
theorem lnGammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.lnGamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.lnGamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = fitC (AzComplexBigExpFloat.pair (roundVal pRe mRe (CSpec.lnGamma (ratCVal w)).1)
          (roundVal pIm mIm (CSpec.lnGamma (ratCVal w)).2)) pRe pIm mRe mIm true true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnGammaGaussianRatPrecRoundFuel_complete pRe pIm mRe mIm w h1 h2
  exact ⟨F, fun fuel f1 f2 => by rw [lnGammaGaussianRatPrecRoundFuel_eq, hF fuel f1 f2]⟩

end

/-- **`ln |Γ(w)|` of a Gaussian rational with explicit fuel** is the fitted correct rounding of the real part of `CSpec.lnGamma`, or
`NaN` if the fuel runs out. -/
theorem lnAbsGammaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode = AzFloat.fitRange (roundVal p mode (CSpec.lnGamma (ratCVal w)).1) p mode true ∨
      lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode = (.nan, .eq) := by
  unfold lnAbsGammaGaussianRatPrecRoundFuel
  rcases AzComplexBigExpFloat.lnAbsGammaGaussianRatPrecRoundFuel_eq_or fuel w p mode with h | h
  · exact Or.inl (congrArg (fun r => AzFloat.fitRange r p mode true) h)
  · exact Or.inr (congrArg (fun r => AzFloat.fitRange r p mode true) h)

/-- **Enough fuel gives the correctly rounded `ln |Γ(w)|`** for a Gaussian rational `w`, unless the exact value is a rounding
boundary. -/
theorem lnAbsGammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ v : ℝ, (CSpec.lnGamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode
      = AzFloat.fitRange (roundVal p mode (CSpec.lnGamma (ratCVal w)).1) p mode true := by
  obtain ⟨F, hF⟩ := AzComplexBigExpFloat.lnAbsGammaGaussianRatPrecRoundFuel_complete w p mode h
  exact ⟨F, fun fuel hfuel => by unfold lnAbsGammaGaussianRatPrecRoundFuel; rw [hF fuel hfuel]⟩

end Azurite.AzComplexFloat
