/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.InvHyp
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig
public import Azurite.AzComplexBigExpFloat.Equiv.Pow

@[expose] public section

/-!
# Correct rounding of `asinh z`, `acosh z` and `atanh z`

* `asinhPrecRound_eq_liftC`, `acoshPrecRound_eq_liftC`, `atanhPrecRound_eq_liftC`: for **all** operands the functions are the lifts of
  the specifications `CSpec.asinh`, `CSpec.acosh` and `CSpec.atanh`, whose parts are those of `asin`, `acos` and `atan`.
* `…_eq_roundC`: for a finite `z` (`z ≠ ±1` for the last one) the results are `carcsinh z`, `carccosh z` and `carctanh z` with the two
  parts correctly rounded, independently.
* `…GaussianRatPrecRound_eq_roundC`, `atanhGaussianRatPrecRound_eq`: the same for a Gaussian rational.

`Equiv/InvHypDLMF.lean` identifies the three functions with the principal values of DLMF §4.37(ii), and on the branch cuts with the
limits from one side.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `asinh v`. -/
noncomputable def asinh (v : CVal) : CVal := (asinIm (v.2, v.1), asinRe (v.2, v.1))

open Classical in
/-- `acosh v`. -/
noncomputable def acosh (v : CVal) : CVal :=
  (asinIm (v.1, v.2.map fun b => max b (-b)), if v.2.getD 0 < 0 then (acosRe v).map fun x => -x else acosRe v)

/-- `atanh v`. -/
noncomputable def atanh (v : CVal) : CVal := (atanIm (v.2, v.1), atanRe (v.2, v.1))

theorem swap_ofComplex (c : ℂ) : ((CVal.ofComplex c).2, (CVal.ofComplex c).1) = CVal.ofComplex (swapC c) := rfl

end CSpec

theorem asinh_ofComplex (c : ℂ) : CSpec.asinh (CVal.ofComplex c) = CVal.ofComplex (carcsinh c) := by
  have h := asin_ofComplex (swapC c)
  unfold CSpec.asinh
  rw [CSpec.swap_ofComplex]
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem atanh_ofComplex {c : ℂ} (h1 : c ≠ 1) (h2 : c ≠ -1) :
    CSpec.atanh (CVal.ofComplex c) = CVal.ofComplex (carctanh c) := by
  have h := atan_ofComplex (c := swapC c)
    (fun h => h1 (by rw [← swapC_swapC c, h]; apply Complex.ext <;> simp [swapC]))
    (fun h => h2 (by rw [← swapC_swapC c, h]; apply Complex.ext <;> simp [swapC]))
  unfold CSpec.atanh
  rw [CSpec.swap_ofComplex]
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem invDelta_abs (x y : ℝ) : invDelta x |y| = invDelta x y := by unfold invDelta invD; rw [sq_abs]

theorem carcsin_abs_im (x y : ℝ) : (carcsin ⟨x, |y|⟩).im = Real.arsinh (invDelta x y) := by
  simp [carcsin, upSign, not_lt.mpr (abs_nonneg y), invDelta_abs]

theorem acosh_ofComplex (c : ℂ) : CSpec.acosh (CVal.ofComplex c) = CVal.ofComplex (carccosh c) := by
  have e : ((CVal.ofComplex c).1, (CVal.ofComplex c).2.map fun b => max b (-b)) = CVal.ofComplex ⟨c.re, |c.im|⟩ := by
    unfold CVal.ofComplex
    refine Prod.ext rfl ?_
    show some (max ((c.im : ℝ) : EReal) (-((c.im : ℝ) : EReal))) = _
    rw [← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max]; rfl
  unfold CSpec.acosh
  rw [e]
  refine Prod.ext ?_ ?_
  · refine (congrArg Prod.snd (asin_ofComplex ⟨c.re, |c.im|⟩)).trans ?_
    show some (((carcsin ⟨c.re, |c.im|⟩).im : ℝ) : EReal) = _
    rw [carcsin_abs_im]; rfl
  · have h : CSpec.acosRe (CVal.ofComplex c) = some (((carccos c).re : ℝ) : EReal) := congrArg Prod.fst (acos_ofComplex c)
    have hs : (CVal.ofComplex c).2.getD 0 < 0 ↔ c.im < 0 := by
      show ((c.im : ℝ) : EReal) < 0 ↔ _
      exact_mod_cast Iff.rfl
    dsimp only
    rw [h]
    simp only [hs]
    show _ = some (((upSign c.im * Real.arccos (invBeta c.re c.im) : ℝ)) : EReal)
    unfold upSign
    split_ifs
    · rw [Option.map_some, ← EReal.coe_neg, neg_one_mul]; rfl
    · rw [one_mul]; rfl

theorem isNegative_iff_getD (x : AzBigExpFloat) : x.isNegative = true ↔ x.toVal.getD 0 < 0 := by
  rw [isNegative_iff_toVal]
  cases x.toVal with
  | none => simp
  | some a => simp

theorem acoshImRound_eq (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : acoshImRound a b p mode
    = roundVal p mode (CSpec.acosh (a.toVal, b.toVal)).2 := by
  unfold acoshImRound signedBy negRounded CSpec.acosh
  dsimp only
  by_cases h : b.isNegative = true
  · rw [ite_eq_left h, ite_eq_left ((isNegative_iff_getD b).mp h), acosReRound_eq, roundVal_map_neg]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isNegative_iff_getD b).mpr h')), acosReRound_eq]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`asinh z`** is the lift of `CSpec.asinh`, for all operands. -/
theorem asinhPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    asinhPrecRound z pRe pIm mRe mIm = liftC CSpec.asinh z pRe pIm mRe mIm := by
  unfold asinhPrecRound liftC CSpec.asinh roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinReRound_eq, asinImRound_eq]
  rfl

/-- **`acosh z`** is the lift of `CSpec.acosh`, for all operands. -/
theorem acoshPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    acoshPrecRound z pRe pIm mRe mIm = liftC CSpec.acosh z pRe pIm mRe mIm := by
  unfold acoshPrecRound liftC roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), acoshImRound_eq, asinImRound_eq, toVal_abs]
  rfl

/-- **`atanh z`** is the lift of `CSpec.atanh`, for all operands. -/
theorem atanhPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    atanhPrecRound z pRe pIm mRe mIm = liftC CSpec.atanh z pRe pIm mRe mIm := by
  unfold atanhPrecRound liftC CSpec.atanh roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), atanReRound_eq, atanImRound_eq]
  rfl

variable {z : AzComplexBigExpFloat}

/-- **`asinh z` is correctly rounded.** -/
theorem asinhPrecRound_eq_roundC (hz : z.isFinite = true) :
    asinhPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carcsinh (toComplex z)) := by
  rw [asinhPrecRound_eq_liftC, liftC_finite (g := carcsinh) hz (asinh_ofComplex _)]

/-- **`acosh z` is correctly rounded.** -/
theorem acoshPrecRound_eq_roundC (hz : z.isFinite = true) :
    acoshPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carccosh (toComplex z)) := by
  rw [acoshPrecRound_eq_liftC, liftC_finite (g := carccosh) hz (acosh_ofComplex _)]

/-- **`atanh z` is correctly rounded** for `z ≠ ±1`. -/
theorem atanhPrecRound_eq_roundC (hz : z.isFinite = true) (h1 : toComplex z ≠ 1) (h2 : toComplex z ≠ -1) :
    atanhPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carctanh (toComplex z)) := by
  rw [atanhPrecRound_eq_liftC, liftC_finite (g := carctanh) hz (atanh_ofComplex h1 h2)]

variable (w : AzGaussianRat)

theorem toComplex_swapRat : (swapRat w).toComplex = swapC w.toComplex := by
  unfold swapRat; rw [AzGaussianRat.toComplex_ofParts]; rfl

/-- **`asinh w` is correctly rounded** for a Gaussian rational `w`. -/
theorem asinhGaussianRatPrecRound_eq_roundC : asinhGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (carcsinh w.toComplex) := by
  unfold asinhGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinRatReRound_eq, asinRatImRound_eq, toComplex_swapRat, roundC_eq]
  rfl

/-- **`acosh w` is correctly rounded** for a Gaussian rational `w`. -/
theorem acoshGaussianRatPrecRound_eq_roundC : acoshGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (carccosh w.toComplex) := by
  have h1 : (AzGaussianRat.ofParts w.re w.im.abs).toComplex = ⟨w.toComplex.re, |w.toComplex.im|⟩ := by
    rw [AzGaussianRat.toComplex_ofParts, AzRat.toRat_abs, Rat.cast_abs]; rfl
  have h2 : (if (!w.im.sign) = true then -(carccos w.toComplex).re else (carccos w.toComplex).re) = (carccosh w.toComplex).im := by
    show _ = upSign w.toComplex.im * Real.arccos _
    unfold upSign
    by_cases h : (!w.im.sign) = true
    · rw [ite_eq_left h, ite_eq_left (show w.toComplex.im < 0 from (not_sign_iff w.im).mp h), neg_one_mul]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' : w.toComplex.im < 0 => h ((not_sign_iff w.im).mpr h')), one_mul]; rfl
  unfold acoshGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinRatImRound_eq, h1, carcsin_abs_im,
    signedBy_eq (hf := fun m => acosRatReRound_eq pIm m w), h2, roundC_eq]
  rfl

/-- **`atanh w`** is the rounding of `CSpec.atanh`, for all Gaussian rationals `w`. -/
theorem atanhGaussianRatPrecRound_eq : atanhGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.atanh (CVal.ofComplex w.toComplex)) := by
  unfold atanhGaussianRatPrecRound roundCVal CSpec.atanh
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), atanRatReRound_eq, atanRatImRound_eq, toComplex_swapRat,
    CSpec.swap_ofComplex]
  unfold CSpec.atanRe
  rw [ite_eq_left (CSpec.isFin_ofComplex _), CSpec.val_ofComplex]

/-- **`atanh w` is correctly rounded** for a Gaussian rational `w ≠ ±1`. -/
theorem atanhGaussianRatPrecRound_eq_roundC (h1 : w.toComplex ≠ 1) (h2 : w.toComplex ≠ -1) :
    atanhGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (carctanh w.toComplex) := by
  rw [atanhGaussianRatPrecRound_eq, atanh_ofComplex h1 h2, roundC]

end

end Azurite.AzComplexBigExpFloat
