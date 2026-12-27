/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzComplexBigExpFloat.PowFloatGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Pow
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat

@[expose] public section

/-!
# Correct rounding of `z ^ w` for a complex float `z` and a Gaussian rational `w`

* `powGaussianRatPrecRound_eq`: for **all** `z` the result is the rounded value of the specification `CSpec.pow` at `z` and the
  exact `w`.
* `powGaussianRatPrecRound_eq_roundC`: for a finite `z ≠ 0` it is `z ^ w` in `ℂ` with the two parts correctly rounded,
  independently, in every pair of precisions and modes.

For a zero or a `z` that is not finite, the logarithm of the absolute value is infinite or undefined (`lnAbs_special`), so the
angle `uθ + vL` is finite only for a real `w`, and then `floatRatDirPart` has the sign of its cosine or sine
(`floatRatDirPart_spec`).  The rest is `powSpecialOf_eq`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

theorem clsE_div_pos (k : ℝ) {D : ℝ} (hD : 0 < D) : clsE (some ((k / D : ℝ) : EReal)) = clsE (some (k : EReal)) := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [clsE_neg' h, clsE_neg' (div_neg_of_neg_of_pos h hD)]
  · rw [zero_div]
  · rw [clsE_pos h, clsE_pos (div_pos h hD)]

theorem kinds_congr {u u' v v' : Option EReal} (L θ : Option EReal) (h1 : clsE u = clsE u') (h2 : clsE v = clsE v') :
    (sumClsE (CSpec.bind₂ Spec.sub (CSpec.mulZ u L) (CSpec.mulZ v θ)),
        sumClsE (CSpec.bind₂ Spec.add (CSpec.mulZ u θ) (CSpec.mulZ v L)))
      = (sumClsE (CSpec.bind₂ Spec.sub (CSpec.mulZ u' L) (CSpec.mulZ v' θ)),
        sumClsE (CSpec.bind₂ Spec.add (CSpec.mulZ u' θ) (CSpec.mulZ v' L))) := by
  simp only [bind₂_sub, sumClsE_add, clsE_map_neg, clsE_mulZ, h1, h2]

/-- The logarithm of the absolute value of a zero or of a number that is not finite is infinite or undefined. -/
theorem lnAbs_special {z : AzComplexBigExpFloat} (hs : ¬ (z.isFinite = true ∧ z.isZero = false)) :
    clsE (CSpec.lnAbs false (toCVal z)) = .nan ∨ ∃ s, clsE (CSpec.lnAbs false (toCVal z)) = .inf s := by
  by_cases hf : z.isFinite = true
  · have h0 : z.isZero = true := by
      by_contra hc
      exact hs ⟨hf, by simpa using hc⟩
    refine Or.inr ⟨false, ?_⟩
    rw [(isZero_iff z).mp h0]
    unfold CSpec.lnAbs
    rw [ite_eq_right (CSpec.not_isInf_ofComplex 0), ite_eq_left (CSpec.isFin_ofComplex 0), CSpec.val_ofComplex]
    simp [CSpec.halfLog, lnS, clsE_bot]
  · unfold CSpec.lnAbs
    split_ifs with h' h''
    · exact Or.inr ⟨true, clsE_top⟩
    · rw [(isFin_toCVal z).mp h''] at hf; exact absurd rfl hf
    · exact Or.inl rfl

/-- If the logarithm of the absolute value is undefined, so is the argument. -/
theorem powArg_nan_of_lnAbs (zn : Bool) {z : AzComplexBigExpFloat} (h : clsE (CSpec.lnAbs false (toCVal z)) = .nan) :
    clsE (CSpec.powArg zn (toCVal z)) = .nan := by
  have hz : z.isZero = false := by
    by_contra hc
    have hc' : z.isZero = true := by simpa using hc
    rw [(isZero_iff z).mp hc'] at h
    unfold CSpec.lnAbs at h
    rw [ite_eq_right (CSpec.not_isInf_ofComplex 0), ite_eq_left (CSpec.isFin_ofComplex 0), CSpec.val_ofComplex] at h
    simp [CSpec.halfLog, lnS, clsE_bot] at h
  have hi : ¬ z.isInfinite = true := fun hc => by
    unfold CSpec.lnAbs at h
    rw [ite_eq_left ((isInf_toCVal z).mpr hc), clsE_top] at h
    simp at h
  have hf : ¬ z.isFinite = true := fun hc => by
    have h0 : toComplex z ≠ 0 := fun h' => by rw [(toComplex_eq_zero hc).mp h'] at hz; simp at hz
    rw [toCVal_of_isFinite hc, lnAbs_ofComplex h0] at h
    simp [clsE] at h
    split_ifs at h
  rw [powArg_of_not_isZero zn hz]
  unfold isInfinite at hi
  unfold isFinite at hf
  cases hre : z.re <;> cases him : z.im <;> rw [hre, him] at hi hf <;>
    simp_all [AzBigExpFloat.isInfinite, AzBigExpFloat.isFinite, CSpec.bind₂, clsE]

theorem clsE_coe_fin {r : ℝ} (h : r ≠ 0) : ∃ s, clsE (some (r : EReal)) = .fin s := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨_, clsE_neg' h⟩
  · exact ⟨_, clsE_pos h⟩

/-- **The direction.** -/
theorem floatRatDirPart_spec (zn sn : Bool) (z : AzComplexBigExpFloat) {w : AzGaussianRat} (hw : w ≠ 0)
    (hL : clsE (CSpec.lnAbs false (toCVal z)) = .nan ∨ ∃ s, clsE (CSpec.lnAbs false (toCVal z)) = .inf s) {φ : ℝ}
    (hφ : CSpec.bind₂ Spec.add (CSpec.mulZ (some ((w.toComplex.re : ℝ) : EReal)) (CSpec.powArg zn (toCVal z)))
      (CSpec.mulZ (some ((w.toComplex.im : ℝ) : EReal)) (CSpec.lnAbs false (toCVal z))) = some (φ : EReal)) :
    ∃ ρ : ℝ, 0 < ρ ∧ floatRatDirPart zn sn z w = (roundVal 2 .Nearest (some ((ρ * cosSin sn φ : ℝ) : EReal))).1 := by
  have hθ := powArg_not_inf zn (toCVal z)
  obtain ⟨x, y, hx, hy, hxy⟩ := add_fin (by rw [hφ]; exact sumClsE_coe φ)
  rw [hφ, Option.some.injEq, EReal.coe_eq_coe_iff] at hxy
  -- the imaginary part of `w` is `0`
  have hv : w.toComplex.im = 0 := by
    by_contra hv
    obtain ⟨s, hs⟩ := clsE_coe_fin hv
    have hc := clsE_mulZ (some ((w.toComplex.im : ℝ) : EReal)) (CSpec.lnAbs false (toCVal z))
    rw [hy, hs] at hc
    have hy' : clsE (some (y : EReal)) = .zero ∨ ∃ t, clsE (some (y : EReal)) = .fin t := by
      rcases eq_or_ne y 0 with rfl | h
      · exact Or.inl (by rw [EReal.coe_zero, clsE_zero])
      · exact Or.inr (clsE_coe_fin h)
    rcases hL with h | ⟨t, h⟩ <;> rw [h] at hc <;> rcases hy' with h' | ⟨t', h'⟩ <;> rw [h'] at hc <;>
      simp [Cls.mul] at hc
  have hu : w.toComplex.re ≠ 0 := fun h => hw ((toComplex_eq_zero_iff w).mp (Complex.ext h hv))
  have hx' := mulZ_fin hx
  have hy' := mulZ_fin hy
  rw [realOf_coe] at hx' hy'
  rw [hv, zero_mul] at hy'
  obtain ⟨b1, b2, b3, -⟩ := powDirBase_spec zn z
  have hxe : x = (if (powDirBase zn z).2 then -1 else 1) * (w.toComplex.re * Complex.arg (toComplex (powDirBase zn z).1)) := by
    rw [hx']
    cases hA : CSpec.powArg zn (toCVal z) with
    | none =>
      rw [hA] at hx
      have : CSpec.mulZ (some ((w.toComplex.re : ℝ) : EReal)) none = none := by
        unfold CSpec.mulZ
        rw [ite_eq_right (by simp [hu])]
        rfl
      rw [this] at hx
      exact absurd hx (by simp)
    | some A =>
      rw [hA] at hθ
      induction A with
      | top => exact absurd clsE_top (hθ true)
      | bot => exact absurd clsE_bot (hθ false)
      | coe t => rw [realOf_coe, b3 t hA]; ring
  have hwc : (AzGaussianRat.ofParts w.re 0).toComplex = ((w.toComplex.re : ℝ) : ℂ) := by
    rw [AzGaussianRat.toComplex_ofParts, AzRat.toRat_zero]
    apply Complex.ext
    · rfl
    · simp
  have hne : toComplex (powDirBase zn z).1 ^ ((w.toComplex.re : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero b2]; exact Complex.exp_ne_zero _
  refine ⟨_, norm_pos_iff.mpr hne, ?_⟩
  unfold floatRatDirPart
  dsimp only
  rw [floatPowRatPart_eq, hwc]
  have key := fun sn => partOf_cpow_real sn b2 w.toComplex.re
  rw [show (⟨fval (powDirBase zn z).1.re, fval (powDirBase zn z).1.im⟩ : ℂ) = toComplex (powDirBase zn z).1 from rfl, key,
    hxy, hxe, hy', add_zero]
  generalize w.toComplex.re * Complex.arg (toComplex (powDirBase zn z).1) = X
  generalize ‖toComplex (powDirBase zn z).1 ^ ((w.toComplex.re : ℝ) : ℂ)‖ = ρ
  cases (powDirBase zn z).2
  · cases sn <;> simp [cosSin]
  · cases sn
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, cosSin, Real.cos_neg]
    · simp only [Bool.and_self, ↓reduceIte, neg_mul, one_mul, cosSin]
      rw [Real.sin_neg, mul_neg, roundVal_neg]
      rfl

/-- **Every part follows the rule**, for all bases. -/
theorem powGaussianRatPart_eq (zn sn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : powGaussianRatPart zn sn z w p mode
      = roundVal p mode (CSpec.part sn (CSpec.powRuleAt zn (toCVal z) (CVal.ofComplex w.toComplex))) := by
  have hone : (if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound .one p mode)
      = roundVal p mode (CSpec.part sn (CVal.ofComplex 1)) := by
    cases sn
    · exact setPrecRound_eq_roundVal toVal_one' p mode
    · show (AzBigExpFloat.zero, Ordering.eq) = roundVal p mode (some ((0 : ℝ) : EReal))
      rw [EReal.coe_zero, roundVal_zero]
  unfold powGaussianRatPart
  by_cases h : (decide (w = 0) || isOne z) = true
  · rw [ite_eq_left h, hone]
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rw [(toComplex_eq_zero_iff w).mpr (of_decide_eq_true h), powRuleAt_zero]
    · rw [(isOne_iff z).mp h, powRuleAt_one]
  rw [ite_eq_right h]
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨hw, h1⟩ := h
  by_cases hf : z.isFinite = true ∧ z.isZero = false
  · rw [dite_eq_left hf]
    have h0 : toComplex z ≠ 0 := fun h0 => by
      rw [(toComplex_eq_zero hf.1).mp h0] at hf
      exact Bool.false_ne_true hf.2.symm
    rw [floatPowRatPart_eq, toCVal_of_isFinite hf.1, powRuleAt_ofComplex zn h0, part_ofComplex]
    rfl
  rw [dite_eq_right hf]
  have hL := lnAbs_special hf
  have hD := den_pos w
  have e1 : clsE (numFloat w).re.toVal = clsE (some ((w.toComplex.re : ℝ) : EReal)) := by
    rw [toComplex_re_eq, clsE_div_pos _ hD]
    exact congrArg clsE (toVal_ofAzInt _)
  have e2 : clsE (numFloat w).im.toVal = clsE (some ((w.toComplex.im : ℝ) : EReal)) := by
    rw [toComplex_im_eq, clsE_div_pos _ hD]
    exact congrArg clsE (toVal_ofAzInt _)
  rw [powKinds_eq, kinds_congr _ _ e1 e2]
  refine powSpecialOf_eq sn ?_ ?_ (powArg_nan_of_lnAbs zn) (powArg_not_inf zn _) (Or.inl hL)
    (fun φ hφ => floatRatDirPart_spec zn sn z hw hL hφ) p mode
  · rintro ⟨h2, -⟩
    rcases hL with h | ⟨s, h⟩ <;> rw [h] at h2 <;> simp at h2
  · rintro ⟨h2, h3⟩
    have a1 := clsE_eq_zero h2
    have a2 := clsE_eq_zero h3
    rw [Option.some.injEq, EReal.coe_eq_zero] at a1 a2
    exact hw ((toComplex_eq_zero_iff w).mp (Complex.ext a1 a2))

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem powGaussianRatRulePrecRound_eq (zn : Bool) (z : AzComplexBigExpFloat) (w : AzGaussianRat) :
    powGaussianRatRulePrecRound zn z w pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.powRuleAt zn (toCVal z) (CVal.ofComplex w.toComplex)) := by
  unfold powGaussianRatRulePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [powGaussianRatPart_eq, powGaussianRatPart_eq]
  rfl

/-- **`z ^ w`** for a complex float `z` and a Gaussian rational `w`. -/
theorem powGaussianRatPrecRound_eq (z : AzComplexBigExpFloat) (w : AzGaussianRat) :
    powGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.pow (toCVal z) (CVal.ofComplex w.toComplex)) := by
  have hneg : AzInt.compare w.num.re 0 = .lt ↔ w.toComplex.re < 0 := by
    rw [AzInt.compare_eq_compare_toInt, compare_lt_iff_lt, AzInt.toInt_zero, toComplex_re_eq, div_neg_iff]
    constructor
    · intro h; exact Or.inr ⟨by exact_mod_cast h, den_pos w⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd (den_pos w) (not_lt.mpr h.le)
      · exact_mod_cast h
  unfold powGaussianRatPrecRound CSpec.pow
  by_cases h : z.isZero = true ∧ AzInt.compare w.num.re 0 = .lt
  · rw [ite_eq_left (by simpa using h), ite_eq_left ⟨(isZero_iff z).mp h.1, _, rfl, by
      exact_mod_cast hneg.mp h.2⟩]
    rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right (fun hc => h ⟨(isZero_iff z).mpr hc.1, by
      obtain ⟨a, ha, ha'⟩ := hc.2
      have : a = ((w.toComplex.re : ℝ) : EReal) := (Option.some.inj ha).symm
      rw [this] at ha'
      exact hneg.mpr (by exact_mod_cast ha')⟩)]
    exact powGaussianRatRulePrecRound_eq pRe pIm mRe mIm false z w

/-- **`z ^ w` is correctly rounded** for a finite `z ≠ 0` and a Gaussian rational `w`. -/
theorem powGaussianRatPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0)
    (w : AzGaussianRat) : powGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (toComplex z ^ w.toComplex) := by
  rw [powGaussianRatPrecRound_eq, toCVal_of_isFinite hz]
  unfold CSpec.pow
  rw [ite_eq_right (fun h => h0 (CSpec.ofComplex_injective h.1)), powRuleAt_ofComplex false h0]
  rfl

end

end Azurite.AzComplexBigExpFloat
