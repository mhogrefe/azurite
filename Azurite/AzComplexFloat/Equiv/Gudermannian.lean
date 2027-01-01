/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Gudermannian
public import Azurite.AzComplexFloat.Equiv.Tan
public import Azurite.AzComplexBigExpFloat.Equiv.Gudermannian

@[expose] public section

/-!
# The Gudermannian function on `AzComplexFloat`: correctness

* `gdPrecRound_eq`, `gdInvPrecRound_eq`: for **all** `z` the parts are the fitted correct roundings of those of `CSpec.gd` and `CSpec.gdInv` of
  `AzComplexBigExpFloat/Equiv/Gudermannian.lean`, with the opposite sign of the angle if the zero that chooses the side of a cut is `−0`.
* `gdPrecRound_eq_roundC`, `gdInvPrecRound_eq_roundC`: for a finite `z` the results are `gdValue z` and `gdInvValue z`, which are `cgd z` and
  `cgdInv z`, or on the cuts with `−0` the values on the other side.
* `gdGaussianRatPrecRound_eq_roundC`, `gdInvGaussianRatPrecRound_eq_roundC`: the same for Gaussian rationals.

The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

/-- `|gdLog x y|` falls with `|x|`. -/
theorem gdLog_decays {y : ℝ} (hc : Real.cos y ≠ 0) (hy : Real.sin y ≠ 0) (x x' : ℝ) (h : |x| ≤ |x'|) :
    (0 < gdLog x' y ∧ gdLog x' y ≤ gdLog x y) ∨ (gdLog x' y < 0 ∧ gdLog x y ≤ gdLog x' y) := by
  have key : ∀ {y : ℝ}, Real.cos y ≠ 0 → 0 < Real.sin y → 0 < gdLog x' y ∧ gdLog x' y ≤ gdLog x y := fun {y} hc hs => by
    obtain ⟨p1, p2⟩ := gd_pos (x := x) (Or.inr hc)
    obtain ⟨q1, q2⟩ := gd_pos (x := x') (Or.inr hc)
    have hch : Real.cosh x ≤ Real.cosh x' := Real.cosh_le_cosh.mpr h
    unfold gdLog
    constructor
    · exact half_pos (Real.log_pos ((one_lt_div q2).mpr (by linarith)))
    · refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos q1 q2) ?_) two_pos.le
      rw [div_le_div_iff₀ q2 p2]
      nlinarith
  rcases lt_or_gt_of_ne hy with hs | hs
  · obtain ⟨h1, h2⟩ := key (y := -y) (by rwa [Real.cos_neg]) (by rw [Real.sin_neg]; linarith)
    rw [gdLog_neg] at h1 h2
    rw [gdLog_neg] at h2
    exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl (key hc hs)

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-- The angle: `CSpec.gdRe`, with the opposite sign for `x = −0`. -/
noncomputable def gdAngle (x y : AzFloat) : Option EReal :=
  if x.isNegZero then (CSpec.gdRe (x.big.toVal, y.big.toVal)).map fun v => -v else CSpec.gdRe (x.big.toVal, y.big.toVal)

theorem gdArgFit_eq (x y : AzFloat) : gdArgFit x y p mode = AzFloat.fitRange (roundVal p mode (gdAngle x y)) p mode x.signBit := by
  unfold gdArgFit gdAngle signedBy negRounded
  split_ifs
  · rw [gdArgPart_eq, roundVal_map_neg]
  · rw [gdArgPart_eq]

theorem gdLogFit_eq (x y : AzFloat) : gdLogFit x y p mode
    = AzFloat.fitRange (roundVal p mode (CSpec.gdIm (x.big.toVal, y.big.toVal))) p mode (sinCosSign true y) := by
  unfold gdLogFit
  by_cases hc : (x.big.isNormal && y.big.isNormal) = true
  · rw [ite_eq_left hc]
    rw [Bool.and_eq_true] at hc
    obtain ⟨hx, hy⟩ := hc
    have hyf := ((isNormal_iff_isFinite_ne_zero _).mp hy).1
    have hval : ∀ u : AzBigExpFloat, u.isNormal = true →
        CSpec.gdIm (u.toVal, y.big.toVal) = some ((gdLog (fval u) (fval y.big) : ℝ) : EReal) := fun u hu => by
      rw [toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero u).mp hu).1, toVal_of_isFinite hyf]
      exact (gdParts_ofComplex _ _).2
    rw [fitDecay_eq p mode (g := fun u => gdLog u (fval y.big)) (fun u hu => by rw [gdLogPart_eq, hval u hu])
      (fun u v h => gdLog_decays (cos_fval_ne_zero hy) (sin_fval_ne_zero hy) u v (by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h2
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)) hx, hval _ hx]
    refine (AzFloat.fitRange_roundVal_sign p mode ?_ _).symm
    obtain ⟨q, r, hd, hq, hr⟩ := gdLogData_float ((isNormal_iff_isFinite_ne_zero _).mp hx).1 hy
    rw [hq, hr]
    exact (irrational_gdLog q hd.hy).ne_zero
  · rw [ite_eq_right hc, gdLogPart_eq]

variable (z : AzComplexFloat)

/-- **`gd z`** for all `z`. -/
theorem gdPrecRound_eq : gdPrecRound z pRe pIm mRe mIm
    = pair (AzFloat.fitRange (roundVal pRe mRe (gdAngle z.re z.im)) pRe mRe z.re.signBit)
      (AzFloat.fitRange (roundVal pIm mIm (CSpec.gd z.toBig.toCVal).2) pIm mIm (sinCosSign true z.im)) := by
  unfold gdPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), gdArgFit_eq, gdLogFit_eq]
  rfl

/-- **`gd⁻¹ z`** for all `z`. -/
theorem gdInvPrecRound_eq : gdInvPrecRound z pRe pIm mRe mIm
    = pair (AzFloat.fitRange (roundVal pRe mRe (CSpec.gdInv z.toBig.toCVal).1) pRe mRe (sinCosSign true z.re))
      (AzFloat.fitRange (roundVal pIm mIm (gdAngle z.im z.re)) pIm mIm z.im.signBit) := by
  unfold gdInvPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), gdArgFit_eq, gdLogFit_eq]
  rfl

/-- `gd z`; for a real part `−0` it is on the left side of the cuts. -/
noncomputable def gdValue : ℂ :=
  if z.re.isNegZero then ⟨-(cgd z.toBig.toComplex).re, (cgd z.toBig.toComplex).im⟩ else cgd z.toBig.toComplex

/-- `gd⁻¹ z`; for an imaginary part `−0` it is on the lower side of the cuts. -/
noncomputable def gdInvValue : ℂ :=
  if z.im.isNegZero then (starRingEnd ℂ) (cgdInv z.toBig.toComplex) else cgdInv z.toBig.toComplex

theorem gdParts_eq (hz : z.toBig.isFinite = true) : CSpec.gdRe (z.re.big.toVal, z.im.big.toVal) = some (((cgd z.toBig.toComplex).re : ℝ) : EReal) ∧
    CSpec.gdIm (z.re.big.toVal, z.im.big.toVal) = some (((cgd z.toBig.toComplex).im : ℝ) : EReal) ∧
    CSpec.gdRe (z.im.big.toVal, z.re.big.toVal) = some (((cgdInv z.toBig.toComplex).im : ℝ) : EReal) ∧
    CSpec.gdIm (z.im.big.toVal, z.re.big.toVal) = some (((cgdInv z.toBig.toComplex).re : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z.toBig).mp hz
  have h1' : z.re.big.isFinite = true := h1
  have h2' : z.im.big.isFinite = true := h2
  obtain ⟨q, hq⟩ := exists_rat_fval h1'
  obtain ⟨r, hr⟩ := exists_rat_fval h2'
  have e1 : cgd z.toBig.toComplex = ⟨gdArg (fval z.re.big) (fval z.im.big), gdLog (fval z.re.big) (fval z.im.big)⟩ :=
    cgd_eq (Or.inr (hr ▸ cos_ratCast_ne_zero r)) (show Complex.cosh ((⟨fval z.re.big, fval z.im.big⟩ : ℂ) / 2) ≠ 0 by
      rw [hq, hr]; exact cosh_half_ne_zero q r)
  have e2 : cgdInv z.toBig.toComplex = ⟨gdLog (fval z.im.big) (fval z.re.big), gdArg (fval z.im.big) (fval z.re.big)⟩ :=
    cgdInv_eq (Or.inr (hq ▸ cos_ratCast_ne_zero q)) (show Complex.cosh ((⟨fval z.im.big, fval z.re.big⟩ : ℂ) / 2) ≠ 0 by
      rw [hq, hr]; exact cosh_half_ne_zero r q)
  rw [e1, e2, toVal_of_isFinite h1', toVal_of_isFinite h2']
  exact ⟨(gdParts_ofComplex _ _).1, (gdParts_ofComplex _ _).2, (gdParts_ofComplex _ _).1, (gdParts_ofComplex _ _).2⟩

/-- **`gd z` is correctly rounded** for a finite `z`. -/
theorem gdPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : gdPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (gdValue z)) pRe pIm mRe mIm z.re.signBit (sinCosSign true z.im) := by
  obtain ⟨h1, h2, -, -⟩ := gdParts_eq z hz
  have hi : (CSpec.gd z.toBig.toCVal).2 = some (((cgd z.toBig.toComplex).im : ℝ) : EReal) := h2
  rw [gdPrecRound_eq, roundC_eq, hi]
  unfold gdAngle gdValue
  rw [h1]
  split_ifs
  · rw [Option.map_some, ← EReal.coe_neg]; rfl
  · rfl

/-- **`gd⁻¹ z` is correctly rounded** for a finite `z`. -/
theorem gdInvPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : gdInvPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (gdInvValue z)) pRe pIm mRe mIm (sinCosSign true z.re) z.im.signBit := by
  obtain ⟨-, -, h1, h2⟩ := gdParts_eq z hz
  have hi : (CSpec.gdInv z.toBig.toCVal).1 = some (((cgdInv z.toBig.toComplex).re : ℝ) : EReal) := h2
  rw [gdInvPrecRound_eq, roundC_eq, hi]
  unfold gdAngle gdInvValue
  rw [h1]
  split_ifs
  · rw [Option.map_some, ← EReal.coe_neg]; rfl
  · rfl

/-- **`gd w` is correctly rounded** for every Gaussian rational `w`. -/
theorem gdGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) : gdGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (cgd w.toComplex)) pRe pIm mRe mIm true true := by
  unfold gdGaussianRatPrecRound
  rw [AzComplexBigExpFloat.gdGaussianRatPrecRound_eq_roundC]

/-- **`gd⁻¹ w` is correctly rounded** for every Gaussian rational `w`. -/
theorem gdInvGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) : gdInvGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (cgdInv w.toComplex)) pRe pIm mRe mIm true true := by
  unfold gdInvGaussianRatPrecRound
  rw [AzComplexBigExpFloat.gdInvGaussianRatPrecRound_eq_roundC]

end

end Azurite.AzComplexFloat
