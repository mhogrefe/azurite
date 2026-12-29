/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.PowBase
public import Azurite.AzComplexFloat.Equiv.Exp
public import Azurite.AzComplexFloat.Equiv.GaussianRatPow
public import Azurite.AzComplexFloat.Equiv.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.PowBase

@[expose] public section

/-!
# Correctness of `u^z` and `u^z − 1` on `AzComplexFloat`

`powBasePrecRound_eq` and `powBaseM1PrecRound_eq`: for `u ≥ 1` and **all** `z` the parts are the fitted correct roundings of the specifications `CSpec.powBase u` and
`CSpec.powBaseM1 u`; for a finite `z` these are the numbers `u^z` and `u^z − 1` of `ℂ` (`…_eq_roundC`), and for Gaussian rationals `…GaussianRatPrecRound_eq`.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

/-! ### Growth of the parts -/

theorem rpow_eq_exp {u : ℕ} (hu : 2 ≤ u) (x : ℝ) : (u : ℝ) ^ x = Real.exp (Real.log u * x) :=
  Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < u)) x

theorem log_mul_le {u : ℕ} (hu : 2 ≤ u) {x y : ℝ} (h : x ≤ y) : Real.log u * x ≤ Real.log u * y :=
  mul_le_mul_of_nonneg_left h (Real.log_pos (by exact_mod_cast (by omega : 1 < u))).le

theorem shrinks_rpow_mul {u : ℕ} (hu : 2 ≤ u) {c : ℝ} (hc : c ≠ 0) : Shrinks fun x => (u : ℝ) ^ x * c := fun x y h => by
  simp only [rpow_eq_exp hu]
  exact shrinks_exp_mul hc _ _ (log_mul_le hu h)

theorem grows_rpow_mul_sub_one {u : ℕ} (hu : 2 ≤ u) (c : ℝ) : Grows fun x => (u : ℝ) ^ x * c - 1 := fun x y h => by
  simp only [rpow_eq_exp hu]
  exact grows_exp_mul_sub_one c _ _ (log_mul_le hu h)

/-! ### The parts -/

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

section

variable {u : UInt64} (hu : 2 ≤ u.toNat)

include hu

/-- The cosine or sine of `b ln u` is not `0` for a rational `b ≠ 0`. -/
theorem trig_base_ne_zero {b : ℚ} (hb : b ≠ 0) (sn : Bool) :
    (if sn then Real.sin (Real.log u.toNat * b) else Real.cos (Real.log u.toNat * b)) ≠ 0 := fun h => by
  have := irrational_base hu 0 hb sn
  rw [h, mul_zero] at this
  exact this.ne_zero rfl

theorem fitExp_powBase (sn : Bool) {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    fitExp true (fun a ha => ratPowFloatPart sn (baseRat u) (baseRat_ne_zero hu) a b ha ((isNormal_iff_isFinite_ne_zero _).mp hb).1 p mode) a ha p mode
      = AzFloat.fitRange (roundVal p mode (some ((partOf sn ((u.toNat : ℂ) ^ (⟨fval a, fval b⟩ : ℂ)) : ℝ) : EReal))) p mode true := by
  obtain ⟨r, hr⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero _).mp hb).1
  have hr0 : r ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hr, Rat.cast_zero])
  have hc := trig_base_ne_zero hu hr0 sn
  rw [← hr] at hc
  rw [fitExp_eq p mode (g := fun x => (u.toNat : ℝ) ^ x * _) (fun a ha => by rw [ratPowFloatPart_eq, partOf_base hu])
    (shrinks_rpow_mul hu hc).grows (fun _ => shrinks_rpow_mul hu hc), ← partOf_base hu, toComplex_baseRat, Complex.ofReal_natCast]

theorem fitExpRat_powBase (sn : Bool) (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    fitExpRat true (fun a => powRatPart sn (baseRat u) (.ofParts a b) (baseRat_ne_zero hu) p mode) a p mode
      = AzFloat.fitRange (roundVal p mode (some ((partOf sn ((u.toNat : ℂ) ^ (⟨AzRat.toRat a, AzRat.toRat b⟩ : ℂ)) : ℝ) : EReal))) p mode true := by
  have hc := trig_base_ne_zero hu (toRat_ne_zero hb) sn
  rw [fitExpRat_eq p mode (g := fun x => (u.toNat : ℝ) ^ x * _) (fun a => by rw [powRatPart_eq, AzGaussianRat.toComplex_ofParts, partOf_base hu])
    (shrinks_rpow_mul hu hc).grows (fun _ => shrinks_rpow_mul hu hc), ← partOf_base hu, toComplex_baseRat, Complex.ofReal_natCast]

end

/-- `u^(a + 0i) = u^a`. -/
theorem cpow_ofReal_base (u : UInt64) (a : ℝ) : (u.toNat : ℂ) ^ (⟨a, 0⟩ : ℂ) = ((u.toNat : ℝ) ^ a : ℝ) := by
  have h0 : (0 : ℝ) ≤ u.toNat := Nat.cast_nonneg _
  rw [Complex.ofReal_cpow h0, Complex.ofReal_natCast]
  rfl

theorem fval_eq_zero_of_isZero {x : AzBigExpFloat} (h : x.isZero = true) : fval x = 0 := by rw [fval_isZero h]; rfl

theorem isFinite_of_isZero {x : AzBigExpFloat} (h : x.isZero = true) : x.isFinite = true := by rw [fval_isZero h]; rfl

/-- **`u^z`** for `u ≥ 1` and all `z`. -/
theorem powBasePrecRound_eq {u : UInt64} (hu : u.toNat ≠ 0) (z : AzComplexFloat) : ∃ s t : Bool, powBasePrecRound u z pRe pIm mRe mIm
    = fitC (liftC (CSpec.powBase u.toNat) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm s t := by
  have fin : z.toBig.isFinite = true → liftC (CSpec.powBase u.toNat) z.toBig pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ (⟨fval z.re.big, fval z.im.big⟩ : ℂ)) := fun hf => by
    rw [← powBasePrecRound_eq_liftC, AzComplexBigExpFloat.powBasePrecRound_eq_roundC _ _ _ _ hu hf]
    rfl
  unfold powBasePrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  split_ifs with h1 h2
  · refine ⟨true, true, ?_⟩
    dsimp only
    rw [fitExp_powBase h1.1 false h1.2.1 h1.2.2, fitExp_powBase h1.1 true h1.2.1 h1.2.2,
      fin ((AzComplexBigExpFloat.isFinite_iff _).mpr ⟨h1.2.1, ((isNormal_iff_isFinite_ne_zero _).mp h1.2.2).1⟩)]
    rfl
  · refine ⟨true, z.im.signBit, ?_⟩
    rw [fin ((AzComplexBigExpFloat.isFinite_iff _).mpr ⟨h2.2.1, isFinite_of_isZero h2.2.2⟩), fval_eq_zero_of_isZero h2.2.2, cpow_ofReal_base,
      fitExp_eq pRe mRe (g := fun x => (u.toNat : ℝ) ^ x * 1) (fun a ha => by
        rw [AzBigExpFloat.powBasePrecRound_eq, toVal_of_isFinite ha]
        unfold Spec.nanIf
        rw [ite_eq_right (fun h => by omega), Spec.powBaseOpt_some, Spec.powBase_coe, ite_eq_right (fun h => by omega), mul_one])
        (shrinks_rpow_mul h2.1 one_ne_zero).grows (fun _ => shrinks_rpow_mul h2.1 one_ne_zero), mul_one, roundC_eq, Complex.ofReal_re, Complex.ofReal_im,
      EReal.coe_zero, roundVal_zero]
    rfl
  · obtain ⟨s, t, h⟩ := gaussianRatPowPrecRound_eq pRe pIm mRe mIm (z := baseRat u)
      ((toComplex_eq_zero_iff _).not.mp (by rw [toComplex_baseRat]; exact_mod_cast hu)) z
    refine ⟨s, t, ?_⟩
    rw [h, toComplex_baseRat]
    rfl

/-- **`u^z` is correctly rounded** for `u ≥ 1` and a finite `z`. -/
theorem powBasePrecRound_eq_roundC {u : UInt64} (hu : u.toNat ≠ 0) {z : AzComplexFloat} (hz : z.toBig.isFinite = true) :
    ∃ s t : Bool, powBasePrecRound u z pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ toComplex z.toBig)) pRe pIm mRe mIm s t := by
  obtain ⟨s, t, h⟩ := powBasePrecRound_eq pRe pIm mRe mIm hu z
  exact ⟨s, t, by rw [h, ← powBasePrecRound_eq_liftC, AzComplexBigExpFloat.powBasePrecRound_eq_roundC _ _ _ _ hu hz]⟩

/-- **`u^z − 1`** for `u ≥ 1` and all `z`. -/
theorem powBaseM1PrecRound_eq {u : UInt64} (hu : u.toNat ≠ 0) (z : AzComplexFloat) : ∃ s t : Bool, powBaseM1PrecRound u z pRe pIm mRe mIm
    = fitC (liftC (CSpec.powBaseM1 u.toNat) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm s t := by
  have fin : z.toBig.isFinite = true → liftC (CSpec.powBaseM1 u.toNat) z.toBig pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ (⟨fval z.re.big, fval z.im.big⟩ : ℂ) - 1) := fun hf => by
    rw [← powBaseM1PrecRound_eq_liftC, AzComplexBigExpFloat.powBaseM1PrecRound_eq_roundC _ _ _ _ hu hf]
    rfl
  unfold powBaseM1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  dsimp only
  split_ifs with h1 h2 h3
  · refine ⟨true, true, ?_⟩
    rw [fitExp_powBase h1.1 true h1.2.1 h1.2.2,
      fitExp_eq pRe mRe (g := fun x => (u.toNat : ℝ) ^ x * Real.cos (|fval z.im.big| * Real.log u.toNat) - 1)
        (fun a ha => powM1Round_eq (powM1Float_valid h1.1 ha h1.2.2) pRe mRe) (grows_rpow_mul_sub_one h1.1 _) (fun h => absurd h Bool.false_ne_true),
      fin ((AzComplexBigExpFloat.isFinite_iff _).mpr ⟨h1.2.1, ((isNormal_iff_isFinite_ne_zero _).mp h1.2.2).1⟩), roundC_eq, powBase_sub_one_re h1.1,
      Complex.sub_im, Complex.one_im, sub_zero]
    rfl
  · refine ⟨z.re.signBit, z.im.signBit, ?_⟩
    rw [fin ((AzComplexBigExpFloat.isFinite_iff _).mpr ⟨h2.2.1, isFinite_of_isZero h2.2.2⟩), fval_eq_zero_of_isZero h2.2.2, fval_eq_zero_of_isZero h3,
      cpow_ofReal_base, Real.rpow_zero, roundC_eq, Complex.ofReal_one, sub_self, Complex.zero_re, Complex.zero_im, EReal.coe_zero, roundVal_zero,
      roundVal_zero]
    rfl
  · refine ⟨true, z.im.signBit, ?_⟩
    rw [fin ((AzComplexBigExpFloat.isFinite_iff _).mpr ⟨h2.2.1, isFinite_of_isZero h2.2.2⟩), fval_eq_zero_of_isZero h2.2.2, cpow_ofReal_base,
      fitExp_eq pRe mRe (g := fun x => (u.toNat : ℝ) ^ x * 1 - 1) (fun a ha => by
        rw [AzBigExpFloat.powBaseM1LimPrecRound_eq, toVal_of_isFinite ha, Spec.powBaseM1Opt_some, Spec.powBaseM1_coe, ite_eq_right (fun h => by omega), mul_one])
        (grows_rpow_mul_sub_one h2.1 1) (fun h => absurd h Bool.false_ne_true), mul_one, roundC_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, Complex.ofReal_re, Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
    rfl
  · obtain ⟨s, t, h⟩ := gaussianRatPowPrecRound_eq 2 pIm .Nearest mIm (z := baseRat u)
      ((toComplex_eq_zero_iff _).not.mp (by rw [toComplex_baseRat]; exact_mod_cast hu)) z
    refine ⟨true, t, ?_⟩
    rw [h, toComplex_baseRat, powBaseM1Re_eq]
    rfl

/-- **`u^z − 1` is correctly rounded** for `u ≥ 1` and a finite `z`. -/
theorem powBaseM1PrecRound_eq_roundC {u : UInt64} (hu : u.toNat ≠ 0) {z : AzComplexFloat} (hz : z.toBig.isFinite = true) :
    ∃ s t : Bool, powBaseM1PrecRound u z pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ toComplex z.toBig - 1)) pRe pIm mRe mIm s t := by
  obtain ⟨s, t, h⟩ := powBaseM1PrecRound_eq pRe pIm mRe mIm hu z
  exact ⟨s, t, by rw [h, ← powBaseM1PrecRound_eq_liftC, AzComplexBigExpFloat.powBaseM1PrecRound_eq_roundC _ _ _ _ hu hz]⟩

/-! ### Gaussian rationals -/

theorem toComplex_eq_mk (w : AzGaussianRat) : w.toComplex = ⟨AzRat.toRat w.re, AzRat.toRat w.im⟩ := rfl

/-- **`u^w` is correctly rounded** for `u ≥ 1` and a Gaussian rational `w`. -/
theorem powBaseGaussianRatPrecRound_eq {u : UInt64} (hu : u.toNat ≠ 0) (w : AzGaussianRat) : powBaseGaussianRatPrecRound u w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ w.toComplex)) pRe pIm mRe mIm true true := by
  unfold powBaseGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  split_ifs with h1 hb
  · rw [toComplex_eq_mk, coe_toRat_eq_zero_of_num_eq_zero w.im hb, cpow_ofReal_base,
      fitExpRat_eq pRe mRe (g := fun x => (u.toNat : ℝ) ^ x * 1) (fun a => by
        rw [AzBigExpFloat.powBaseRatPrecRound_eq]
        unfold Spec.nanIf
        rw [ite_eq_right (fun h => by omega), Spec.powBase_coe, ite_eq_right (fun h => by omega), mul_one])
        (shrinks_rpow_mul h1 one_ne_zero).grows (fun _ => shrinks_rpow_mul h1 one_ne_zero), mul_one, roundC_eq, Complex.ofReal_re, Complex.ofReal_im,
      EReal.coe_zero, roundVal_zero]
    rfl
  · rw [fitExpRat_powBase h1 false _ hb, fitExpRat_powBase h1 true _ hb]
    rfl
  · rw [gaussianRatPowGaussianRatPrecRound_eq pRe pIm mRe mIm
      ((toComplex_eq_zero_iff _).not.mp (by rw [toComplex_baseRat]; exact_mod_cast hu)), toComplex_baseRat, Complex.ofReal_natCast]

/-- **`u^w − 1` is correctly rounded** for `u ≥ 1` and a Gaussian rational `w`. -/
theorem powBaseM1GaussianRatPrecRound_eq {u : UInt64} (hu : u.toNat ≠ 0) (w : AzGaussianRat) : powBaseM1GaussianRatPrecRound u w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ w.toComplex - 1)) pRe pIm mRe mIm true true := by
  unfold powBaseM1GaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  dsimp only
  split_ifs with h1 hb
  · rw [toComplex_eq_mk, coe_toRat_eq_zero_of_num_eq_zero w.im hb, cpow_ofReal_base,
      fitExpRat_eq pRe mRe (g := fun x => (u.toNat : ℝ) ^ x * 1 - 1) (fun a => by
        rw [AzBigExpFloat.powBaseM1RatLimPrecRound_eq, Spec.powBaseM1_coe, ite_eq_right (fun h => by omega), mul_one])
        (grows_rpow_mul_sub_one h1 1) (fun h => absurd h Bool.false_ne_true), mul_one, roundC_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, Complex.ofReal_re, Complex.ofReal_im, EReal.coe_zero, roundVal_zero]
    rfl
  · rw [fitExpRat_powBase h1 true _ hb,
      fitExpRat_eq pRe mRe (g := fun x => (u.toNat : ℝ) ^ x * Real.cos (|(AzRat.toRat w.im : ℝ)| * Real.log u.toNat) - 1)
        (fun a => powM1Round_eq (powM1Rat_valid h1 hb) pRe mRe) (grows_rpow_mul_sub_one h1 _) (fun h => absurd h Bool.false_ne_true),
      toComplex_eq_mk, roundC_eq, powBase_sub_one_re h1, Complex.sub_im, Complex.one_im, sub_zero]
    rfl
  · rw [gaussianRatPowGaussianRatPrecRound_eq 2 pIm .Nearest mIm
      ((toComplex_eq_zero_iff _).not.mp (by rw [toComplex_baseRat]; exact_mod_cast hu)), toComplex_baseRat, Complex.ofReal_natCast, powBaseM1RatRe_eq,
      CSpec.powBaseM1_ofComplex hu, roundC_eq, roundC_eq, Complex.sub_im, Complex.one_im, sub_zero]
    rfl

end Azurite.AzComplexFloat
