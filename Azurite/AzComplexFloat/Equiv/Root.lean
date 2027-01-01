/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Root
public import Azurite.AzComplexFloat.Equiv.PowFloatGaussianRat
public import Azurite.AzComplexFloat.Equiv.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Root

@[expose] public section

/-!
# Correctness of the principal roots on `AzComplexFloat`

For a finite `z ≠ 0` and `n ≠ 0` the parts of `rootPrecRound z n` are the fitted correct roundings of those of `z ^ (1/n)`
(`rootPrecRound_eq`), and for an imaginary part `−0` of those of its conjugate, the value on the lower side of the cut
(`rootPrecRound_eq_of_negZero`).  `rootGaussianRatPrecRound_eq` is the same for a Gaussian rational.  The signs of exact zeros are
definitions.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) {n : AzInt}

/-- **The principal root is correctly rounded** for a finite `z ≠ 0`, if the imaginary part of `z` is not `−0`. -/
theorem rootPrecRound_eq {z : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (hn : n ≠ 0)
    (hs : z.im.negZero = false) : ∃ s t : Bool, rootPrecRound z n pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (toComplex z.toBig ^ (n.toInt : ℂ)⁻¹)) pRe pIm mRe mIm s t := by
  rw [rootPrecRound, ite_eq_right hn, ← toComplex_rootExponent]
  exact powGaussianRatPrecRound_eq pRe pIm mRe mIm hz h0 _ hs

/-- **The principal root is correctly rounded** for a finite `z ≠ 0`, on the lower side of the branch cut. -/
theorem rootPrecRound_eq_of_negZero {z : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (hn : n ≠ 0)
    (hs : z.im.negZero = true) : ∃ s t : Bool, rootPrecRound z n pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((starRingEnd ℂ) (toComplex z.toBig ^ (n.toInt : ℂ)⁻¹))) pRe pIm mRe mIm s t := by
  have h := powGaussianRatPrecRound_eq_of_negZero pRe pIm mRe mIm hz h0 (rootExponent n) hs
  rw [toComplex_rootExponent, map_inv₀, map_intCast] at h
  rw [rootPrecRound, ite_eq_right hn]
  exact h

/-- **The principal root is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem rootGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) (hn : n ≠ 0) :
    rootGaussianRatPrecRound w n pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (w.toComplex ^ (n.toInt : ℂ)⁻¹)) pRe pIm mRe mIm true true := by
  rw [rootGaussianRatPrecRound, ite_eq_right hn, gaussianRatPowGaussianRatPrecRound_eq pRe pIm mRe mIm h0,
    toComplex_rootExponent]

end Azurite.AzComplexFloat
