/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TreeT
public import Azurite.AzComplexBigExpFloat.Equiv.LambertW

@[expose] public section

/-!
# Correct rounding of the complex tree function

`treeTPrecRound_eq_liftC` and `treeTGaussianRatPrecRound_eq`: the results are the correct roundings of `CSpec.treeT k`, which is `−W_k(−z)` with the special values
of `CSpec.lambertW`.  For a finite `z ≠ 0` this is the number `−W_k(−z)` of `ℂ` (`treeTPrecRound_eq_roundC`), a solution of `t e^(−t) = z`
(`treeT_mul_exp`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `−v`. -/
noncomputable def neg (v : CVal) : CVal := (v.1.map fun x => -x, v.2.map fun x => -x)

/-- `T_k(v) = −W_k(−v)`. -/
noncomputable def treeT (k : ℤ) (v : CVal) : CVal := neg (lambertW k (neg v))

theorem neg_ofComplex (c : ℂ) : neg (CVal.ofComplex c) = CVal.ofComplex (-c) := by
  unfold neg CVal.ofComplex
  simp only [Option.map_some, Complex.neg_re, Complex.neg_im, EReal.coe_neg]

theorem treeT_ofComplex {c : ℂ} (hc : c ≠ 0) (k : ℤ) : treeT k (CVal.ofComplex c) = CVal.ofComplex (-DLMF.lambertW k (-c)) := by
  unfold treeT
  rw [neg_ofComplex, lambertW_ofComplex (neg_ne_zero.mpr hc), neg_ofComplex]

end CSpec

/-- `t = −W_k(−z)` is a solution of `t e^(−t) = z`. -/
theorem treeT_mul_exp (z : ℂ) (k : ℤ) : -DLMF.lambertW k (-z) * Complex.exp (-(-DLMF.lambertW k (-z))) = z := by
  have := DLMF.dlmf_4_13_1 k (-z)
  rw [neg_neg, neg_mul, this, neg_neg]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem toCVal_neg (z : AzComplexBigExpFloat) : toCVal (-z) = CSpec.neg (toCVal z) :=
  Prod.ext (toVal_neg z.re) (toVal_neg z.im)

theorem negRoundedC_roundCVal (v : CVal) : negRoundedC (roundCVal pRe pIm (-mRe) (-mIm) v) = roundCVal pRe pIm mRe mIm (CSpec.neg v) := by
  unfold roundCVal CSpec.neg
  rw [roundVal_map_neg, roundVal_map_neg]
  rfl

/-- **`T_k(z)`**, for all `z`. -/
theorem treeTPrecRound_eq_liftC (z : AzComplexBigExpFloat) (k : AzInt) :
    treeTPrecRound z k pRe pIm mRe mIm = liftC (CSpec.treeT k.toInt) z pRe pIm mRe mIm := by
  unfold treeTPrecRound
  rw [lambertWPrecRound_eq_liftC]
  unfold liftC
  rw [negRoundedC_roundCVal, toCVal_neg]
  rfl

/-- **`T_k(z)` is correctly rounded** for a finite `z ≠ 0`. -/
theorem treeTPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) (k : AzInt) :
    treeTPrecRound z k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (-DLMF.lambertW k.toInt (-toComplex z)) := by
  rw [treeTPrecRound_eq_liftC, liftC_finite (g := fun c => -DLMF.lambertW k.toInt (-c)) hz (CSpec.treeT_ofComplex h0 _)]

theorem toComplex_neg_rat (w : AzGaussianRat) : (-w).toComplex = -w.toComplex := by
  apply Complex.ext
  · rw [toComplex_re_eq, Complex.neg_re, toComplex_re_eq, show (-w).num.re = -w.num.re from rfl, show (-w).den = w.den from rfl, AzInt.toInt_neg]
    push_cast; ring
  · rw [toComplex_im_eq, Complex.neg_im, toComplex_im_eq, show (-w).num.im = -w.num.im from rfl, show (-w).den = w.den from rfl, AzInt.toInt_neg]
    push_cast; ring

/-- **`T_k(w)`** for all Gaussian rationals `w`. -/
theorem treeTGaussianRatPrecRound_eq (w : AzGaussianRat) (k : AzInt) : treeTGaussianRatPrecRound w k pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.treeT k.toInt (CVal.ofComplex w.toComplex)) := by
  unfold treeTGaussianRatPrecRound CSpec.treeT
  rw [lambertWGaussianRatPrecRound_eq, negRoundedC_roundCVal, CSpec.neg_ofComplex, toComplex_neg_rat]

/-- **`T_k(w)` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem treeTGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) (k : AzInt) :
    treeTGaussianRatPrecRound w k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (-DLMF.lambertW k.toInt (-w.toComplex)) := by
  rw [treeTGaussianRatPrecRound_eq, CSpec.treeT_ofComplex ((toComplex_eq_zero_iff w).not.mpr h0)]
  rfl

end

end Azurite.AzComplexBigExpFloat
