/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GaussianRatPow
public import Azurite.AzComplexBigExpFloat.Equiv.Pow
public import Azurite.AzRat.Equiv.Order

@[expose] public section

/-!
# Correct rounding of `z ^ w` for a Gaussian rational `z` and a complex float `w`

`gaussianRatPowPrecRound_eq`: for **all** `w` (infinities and `NaN`s included) the result is `CSpec.pow`, the specification of
the power of two complex floats, at the exact value of `z`, with both parts correctly rounded.  For `z ≠ 0` and a finite `w` it
is the power of `ℂ` (`gaussianRatPowPrecRound_eq_roundC`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

theorem clsE_coe_ne_nan (r : ℝ) : clsE (some (r : EReal)) ≠ .nan := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [clsE_neg' h]; simp
  · rw [EReal.coe_zero, clsE_zero]; simp
  · rw [clsE_pos h]; simp

theorem clsE_coe_ne_inf (r : ℝ) (s : Bool) : clsE (some (r : EReal)) ≠ .inf s := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [clsE_neg' h]; simp
  · rw [EReal.coe_zero, clsE_zero]; simp
  · rw [clsE_pos h]; simp

section

variable {z : AzGaussianRat}

theorem ratLnCls_eq (h0 : z.toComplex ≠ 0) : ratLnCls z = clsE (some ((Real.log ‖z.toComplex‖ : ℝ) : EReal)) := by
  have hn : 0 < ‖z.toComplex‖ := norm_pos_iff.mpr h0
  have hs := AzGaussianRat.toRat_absSquared_eq z
  unfold ratLnCls
  by_cases h1 : z.absSquared = 1
  · rw [ite_eq_left h1]
    rw [h1, AzRat.toRat_one, Rat.cast_one] at hs
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hs.symm, Real.log_one, EReal.coe_zero, clsE_zero]
  · rw [ite_eq_right h1]
    have hne : ‖z.toComplex‖ ≠ 1 := fun h => h1 (AzRat.toRat_injective (by
      rw [h, one_pow] at hs
      rw [AzRat.toRat_one]; exact_mod_cast hs))
    by_cases h2 : (1 : AzRat) < z.absSquared
    · have h3 := (AzRat.lt_iff_toRat_lt _ _).mp h2
      rw [AzRat.toRat_one] at h3
      have h4 : (1 : ℝ) < ‖z.toComplex‖ ^ 2 := by rw [← hs]; exact_mod_cast h3
      have h5 : 1 < ‖z.toComplex‖ := by
        by_contra hc
        have := pow_le_one₀ (n := 2) hn.le (not_lt.mp hc)
        linarith
      rw [clsE_pos (Real.log_pos h5), decide_eq_true h2]
    · have h3 : ¬ (1 : ℚ) < z.absSquared.toRat := fun h => h2 ((AzRat.lt_iff_toRat_lt _ _).mpr (by
        rw [AzRat.toRat_one]; exact h))
      have h4 : ‖z.toComplex‖ ^ 2 ≤ 1 := by
        rw [← hs]; exact_mod_cast not_lt.mp h3
      have h5 : ‖z.toComplex‖ < 1 := by
        refine lt_of_le_of_ne ?_ hne
        by_contra hc
        have := one_lt_pow₀ (not_le.mp hc) two_ne_zero
        linarith
      rw [clsE_neg' (Real.log_neg hn h5), decide_eq_false h2]

theorem ratArgCls_eq (h0 : z.toComplex ≠ 0) : ratArgCls z = clsE (some ((Complex.arg z.toComplex : ℝ) : EReal)) := by
  unfold ratArgCls
  by_cases h1 : isPosReal z = true
  · rw [ite_eq_left h1, (isPosReal_iff h0).mp h1, EReal.coe_zero, clsE_zero]
  · rw [ite_eq_right h1]
    have hne : Complex.arg z.toComplex ≠ 0 := fun h => h1 ((isPosReal_iff h0).mpr h)
    have him : 0 ≤ z.toComplex.im ↔ 0 ≤ z.num.im.toInt := by
      rw [toComplex_im_eq]
      constructor
      · intro h
        have := (div_nonneg_iff.mp h).resolve_right (fun h => absurd h.2 (not_le.mpr (den_pos z)))
        exact_mod_cast this.1
      · intro h; exact div_nonneg (by exact_mod_cast h) (den_pos z).le
    by_cases h2 : 0 ≤ z.num.im.toInt
    · have := Complex.arg_nonneg_iff.mpr (him.mpr h2)
      rw [clsE_pos (lt_of_le_of_ne this (Ne.symm hne)), decide_eq_true h2]
    · have := Complex.arg_neg_iff.mpr (not_le.mp (fun h => h2 (him.mp h)))
      rw [clsE_neg' this, decide_eq_false h2]

theorem ratPowKinds_eq (h0 : z.toComplex ≠ 0) (w : AzComplexBigExpFloat) : ratPowKinds z w
    = (sumClsE (CSpec.bind₂ Spec.sub (CSpec.mulZ w.re.toVal (some ((Real.log ‖z.toComplex‖ : ℝ) : EReal)))
        (CSpec.mulZ w.im.toVal (some ((Complex.arg z.toComplex : ℝ) : EReal)))),
      sumClsE (CSpec.bind₂ Spec.add (CSpec.mulZ w.re.toVal (some ((Complex.arg z.toComplex : ℝ) : EReal)))
        (CSpec.mulZ w.im.toVal (some ((Real.log ‖z.toComplex‖ : ℝ) : EReal))))) := by
  unfold ratPowKinds
  dsimp only
  rw [ratLnCls_eq h0, ratArgCls_eq h0, cls_eq, cls_eq, bind₂_sub, sumClsE_add, sumClsE_add, clsE_map_neg, clsE_mulZ,
    clsE_mulZ, clsE_mulZ, clsE_mulZ]

/-- **Every part follows the rule**, for all exponents. -/
theorem ratPowPart_eq (sn : Bool) (h0 : z.toComplex ≠ 0) (w : AzComplexBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : ratPowPart sn z h0 w p mode
      = roundVal p mode (CSpec.part sn (CSpec.powRuleAt false (CVal.ofComplex z.toComplex) (toCVal w))) := by
  unfold ratPowPart
  by_cases hw : w.re.isFinite = true ∧ w.im.isFinite = true
  · rw [dite_eq_left hw, ratPowFloatPart_eq, toCVal_of_isFinite ((isFinite_iff w).mpr hw), powRuleAt_ofComplex false h0,
      part_ofComplex]
    rfl
  rw [dite_eq_right hw]
  by_cases h1 : z = 1
  · rw [ite_eq_left h1, h1, AzGaussianRat.toComplex_one, powRuleAt_one]
    cases sn
    · exact setPrecRound_eq_roundVal toVal_one' p mode
    · show (AzBigExpFloat.zero, Ordering.eq) = roundVal p mode (some ((0 : ℝ) : EReal))
      rw [EReal.coe_zero, roundVal_zero]
  rw [ite_eq_right h1, ratPowKinds_eq h0]
  unfold CSpec.powRuleAt
  rw [lnAbs_ofComplex h0, powArg_ofComplex false h0]
  refine powSpecialOf_eq sn ?_ ?_ (fun h => absurd h (clsE_coe_ne_nan _)) (clsE_coe_ne_inf _) ?_ ?_ p mode
  · rintro ⟨h2, h3⟩
    have e1 := clsE_eq_zero h2
    have e2 := clsE_eq_zero h3
    rw [Option.some.injEq, EReal.coe_eq_zero] at e1 e2
    have e : Complex.log z.toComplex = 0 :=
      Complex.ext (by rw [Complex.log_re, e1]; rfl) (by rw [Complex.log_im, e2]; rfl)
    exact h1 (toComplex_eq_one_iff.mp (by rw [← Complex.exp_log h0, e, Complex.exp_zero]))
  · rintro ⟨h2, h3⟩
    have f : ∀ x : AzBigExpFloat, clsE x.toVal = .zero → x.isFinite = true := fun x h => by
      have := clsE_eq_zero h
      rw [← EReal.coe_zero] at this
      exact isFinite_of_toVal_coe this
    exact hw ⟨f _ h2, f _ h3⟩
  · rw [not_and_or] at hw
    exact Or.inr (hw.imp nonfinite_cls nonfinite_cls)
  · intro φ hφ
    obtain ⟨x, y, hx, hy, hxy⟩ := add_fin (by rw [hφ]; exact sumClsE_coe φ)
    rw [hφ, Option.some.injEq, EReal.coe_eq_coe_iff] at hxy
    have hx' := mulZ_fin hx
    have hy' := mulZ_fin hy
    rw [realOf_coe] at hx' hy'
    obtain ⟨u1, u2⟩ := finiteOrZero_spec w.re
    obtain ⟨v1, v2⟩ := finiteOrZero_spec w.im
    refine ⟨_, Real.exp_pos (fval (finiteOrZero w.re) * Real.log ‖z.toComplex‖
      - fval (finiteOrZero w.im) * Complex.arg z.toComplex), ?_⟩
    rw [ratPowFloatPart_eq, partOf_cpow sn h0, hxy, hx', hy', u2, v2]

end

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`z ^ w`** for a Gaussian rational `z` and all `w`. -/
theorem gaussianRatPowPrecRound_eq (z : AzGaussianRat) (w : AzComplexBigExpFloat) :
    gaussianRatPowPrecRound z w pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.pow (CVal.ofComplex z.toComplex) (toCVal w)) := by
  unfold gaussianRatPowPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  by_cases h0 : z = 0
  · rw [dite_eq_left h0, powPrecRound_eq_liftC₂, (toComplex_eq_zero_iff z).mpr h0]
    unfold liftC₂
    have e : toCVal ⟨.zero, .zero⟩ = CVal.ofComplex 0 := by
      rw [toCVal_of_isFinite rfl]
      congr 1
    rw [e]
  · have h0' : z.toComplex ≠ 0 := (toComplex_eq_zero_iff z).not.mpr h0
    rw [dite_eq_right h0]
    dsimp only
    rw [ratPowPart_eq, ratPowPart_eq]
    unfold CSpec.pow
    rw [ite_eq_right (fun h => h0' (CSpec.ofComplex_injective h.1))]
    rfl

/-- **`z ^ w` is correctly rounded** for a Gaussian rational `z ≠ 0` and a finite `w`. -/
theorem gaussianRatPowPrecRound_eq_roundC {z : AzGaussianRat} (h0 : z ≠ 0) {w : AzComplexBigExpFloat}
    (hw : w.isFinite = true) : gaussianRatPowPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (z.toComplex ^ toComplex w) := by
  have h0' : z.toComplex ≠ 0 := (toComplex_eq_zero_iff z).not.mpr h0
  rw [gaussianRatPowPrecRound_eq, toCVal_of_isFinite hw]
  unfold CSpec.pow
  rw [ite_eq_right (fun h => h0' (CSpec.ofComplex_injective h.1)), powRuleAt_ofComplex false h0']
  rfl

end

end Azurite.AzComplexBigExpFloat
