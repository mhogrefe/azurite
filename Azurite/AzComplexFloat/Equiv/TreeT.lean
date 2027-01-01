/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.TreeT
public import Azurite.AzComplexFloat.Equiv.LambertW
public import Azurite.AzComplexBigExpFloat.Equiv.TreeT

@[expose] public section

/-!
# Correctness of the complex tree function on `AzComplexFloat`

`treeTPrecRound_eq_roundC`: for a finite `z ≠ 0` the parts are the fitted correct roundings of `−W_k(−z)`, on the side of the cut that the sign of a zero
imaginary part gives.  `treeTGaussianRatPrecRound_eq` is the same for Gaussian rationals.  The proof uses that fitting into the exponent range commutes with
negation (`fitRange_neg`).
-/

namespace Azurite

theorem AzBigExpFloat.mkFinite_neg (s : Bool) (e : AzInt) (q : ℕ) (m : AzNat) : AzBigExpFloat.mkFinite (!s) e q m = (AzBigExpFloat.mkFinite s e q m).neg := by
  unfold AzBigExpFloat.mkFinite
  split_ifs <;> rfl

theorem AzBigExpFloat.isZero_mkFinite (s : Bool) (e : AzInt) (q : ℕ) {m : AzNat} (hm : m ≠ 0) :
    (AzBigExpFloat.mkFinite s e q m).isZero = false := by
  unfold AzBigExpFloat.mkFinite
  rw [dite_eq_right hm]
  rfl

/-- The negative of a float that is not a zero. -/
theorem AzFloat.neg_mk {x : AzBigExpFloat} {h1 h2} (h : x.isZero = false) : -(⟨x, false, h1, h2⟩ : AzFloat)
    = ⟨x.neg, false, by rw [AzBigExpFloat.inRange_neg]; exact h1, fun h => nomatch h⟩ := by
  show AzFloat.neg _ = _
  unfold AzFloat.neg
  exact ite_eq_right (by show ¬ x.isZero = true; rw [h]; exact Bool.false_ne_true)

theorem AzFloat.fitRange_neg (r : AzBigExpFloat × Ordering) (p : ℕ) [NeZero p] (mode : RoundingMode) (z : Bool) :
    AzFloat.fitRange (-r.1, r.2.swap) p mode (!z) = (-(AzFloat.fitRange r p (-mode) z).1, (AzFloat.fitRange r p (-mode) z).2.swap) := by
  obtain ⟨x, o⟩ := r
  cases x with
  | nan => rfl
  | infinity s => rfl
  | zero => cases z <;> rfl
  | finite s e q m v =>
    show AzFloat.fitRange (.finite (!s) e q m v, o.swap) p mode (!z) = _
    unfold AzFloat.fitRange
    dsimp only
    by_cases h1 : e.compareInt64 1073741823 = .gt
    · have key : (⟨AzFloat.maxFiniteBig (!s) p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel) (by decide +kernel),
          fun h => nomatch h⟩ : AzFloat) = -⟨AzFloat.maxFiniteBig s p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel) (by decide +kernel),
          fun h => nomatch h⟩ := by
        have hm : AzNat.ofNat (2 ^ p - 1) ≠ 0 := fun h => by
          have h1 := congrArg AzNat.toNat h
          rw [AzNat.toNat_ofNat, AzNat.toNat_zero] at h1
          have := Nat.one_lt_two_pow (NeZero.ne p)
          omega
        refine Eq.trans ?_ (AzFloat.neg_mk (AzBigExpFloat.isZero_mkFinite _ _ _ hm)).symm
        congr 1
        exact AzBigExpFloat.mkFinite_neg _ _ _ _
      simp only [h1, ↓reduceDIte, key]
      cases mode <;> cases s <;> rfl
    · by_cases h2 : e.compareInt64 (-1073741823) = .lt
      · have key : (⟨AzFloat.minPositiveBig (!s) p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel) (by decide +kernel),
            fun h => nomatch h⟩ : AzFloat) = -⟨AzFloat.minPositiveBig s p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel)
            (by decide +kernel), fun h => nomatch h⟩ := by
          refine Eq.trans ?_ (AzFloat.neg_mk (AzBigExpFloat.isZero_mkFinite _ _ _ (by decide +kernel : (1 : AzNat) ≠ 0))).symm
          congr 1
        have tag : (o.swap == AzFloat.tagAway (!s) false) = (o == AzFloat.tagAway s false) := by cases o <;> cases s <;> rfl
        simp only [h1, h2, ↓reduceDIte, key, tag]
        generalize (e.compareInt64 (-1073741824) == .eq && (!m.isPowerOfTwo || o == AzFloat.tagAway s false)) = c
        cases mode <;> cases s <;> cases c <;> rfl
      · simp only [h1, h2, ↓reduceDIte]
        rfl

namespace AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat ComplexConjugate

theorem big_neg (x : AzFloat) : (-x).big = -x.big := by
  show (AzFloat.neg x).big = _
  unfold AzFloat.neg
  split_ifs with h
  · rw [fval_isZero h]; rfl
  · rfl

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem negRoundedC_fitC (r : AzComplexBigExpFloat.Rounded) (s t : Bool) : negRoundedC (fitC r pRe pIm (-mRe) (-mIm) s t)
    = fitC (AzComplexBigExpFloat.negRoundedC r) pRe pIm mRe mIm (!s) (!t) := by
  unfold fitC AzComplexBigExpFloat.negRoundedC
  rw [show (-r.1 : AzComplexBigExpFloat).re = -r.1.re from rfl, show (-r.1 : AzComplexBigExpFloat).im = -r.1.im from rfl,
    AzFloat.fitRange_neg (r.1.re, r.2.1), AzFloat.fitRange_neg (r.1.im, r.2.2)]
  rfl

theorem negRoundedC_roundC (c : ℂ) : AzComplexBigExpFloat.negRoundedC (roundC pRe pIm (-mRe) (-mIm) c) = roundC pRe pIm mRe mIm (-c) := by
  unfold roundC
  rw [negRoundedC_roundCVal, CSpec.neg_ofComplex]

/-- **`T_k(z)` is correctly rounded** for a finite `z ≠ 0`. -/
theorem treeTPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (k : AzInt) :
    ∃ s t : Bool, treeTPrecRound z k pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
      (if (-z).im.isNegZero then conj (-DLMF.lambertW (-k.toInt) (-toComplex z.toBig)) else -DLMF.lambertW k.toInt (-toComplex z.toBig)))
      pRe pIm mRe mIm s t := by
  have e : (-z).toBig = -z.toBig := by
    show (⟨(-z.re).big, (-z.im).big⟩ : AzComplexBigExpFloat) = ⟨-z.re.big, -z.im.big⟩
    rw [big_neg, big_neg]
  obtain ⟨h1, h2⟩ := (AzComplexBigExpFloat.isFinite_iff _).mp hz
  have hf : (-z).toBig.isFinite = true := by
    rw [e]; exact (AzComplexBigExpFloat.isFinite_iff _).mpr ⟨isFinite_neg h1, isFinite_neg h2⟩
  have hc : toComplex (-z).toBig = -toComplex z.toBig := by
    rw [e]; exact Complex.ext (fval_neg h1) (fval_neg h2)
  refine ⟨!(-z).re.signBit, !(if k = 0 then (-z).im.signBit else decide (0 < k)), ?_⟩
  unfold treeTPrecRound
  rw [lambertWPrecRound_eq_roundC _ _ _ _ hf (by rw [hc]; exact neg_ne_zero.mpr h0), negRoundedC_fitC, negRoundedC_roundC, hc]
  congr 2
  split_ifs
  · rw [map_neg]
  · rfl

/-- **`T_k(w)` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem treeTGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) (k : AzInt) : treeTGaussianRatPrecRound w k pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (-DLMF.lambertW k.toInt (-w.toComplex))) pRe pIm mRe mIm true true := by
  rw [treeTGaussianRatPrecRound, AzComplexBigExpFloat.treeTGaussianRatPrecRound_eq_roundC _ _ _ _ h0]

end AzComplexFloat

end Azurite
