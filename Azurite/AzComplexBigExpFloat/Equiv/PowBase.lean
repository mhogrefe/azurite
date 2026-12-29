/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowBase
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRatPow
public import Azurite.AzComplexBigExpFloat.Equiv.PowGaussianRat

@[expose] public section

/-!
# Correct rounding of `u^z` and `u^z − 1`

* `powBasePrecRound_eq_liftC`, `powBaseGaussianRatPrecRound_eq`: `u^z` is the correct rounding of `CSpec.powBase u`, the specification of the complex power
  at the base `u`, for all `z`.
* `powBaseM1PrecRound_eq_liftC`, `powBaseM1GaussianRatPrecRound_eq`: `u^z − 1` is that of `CSpec.powBaseM1 u`, the same with `1` subtracted.
* `powBasePrecRound_eq_roundC`, `powBaseM1PrecRound_eq_roundC` and their versions for Gaussian rationals: for `u ≥ 1` and a finite `z` these are the
  numbers `u^z` and `u^z − 1` of `ℂ`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `u^v`. -/
noncomputable def powBase (u : ℕ) (v : CVal) : CVal := pow (CVal.ofComplex ((u : ℝ) : ℂ)) v

/-- `u^v − 1`. -/
noncomputable def powBaseM1 (u : ℕ) (v : CVal) : CVal := ((powBase u v).1.map fun x => x - 1, (powBase u v).2)

theorem powBase_ofComplex {u : ℕ} (hu : u ≠ 0) (c : ℂ) : powBase u (CVal.ofComplex c) = CVal.ofComplex ((u : ℂ) ^ c) := by
  have h0 : ((u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  unfold powBase pow
  rw [ite_eq_right (fun h => h0 (ofComplex_injective h.1)), powRuleAt_ofComplex false h0, Complex.ofReal_natCast]

theorem powBaseM1_ofComplex {u : ℕ} (hu : u ≠ 0) (c : ℂ) : powBaseM1 u (CVal.ofComplex c) = CVal.ofComplex ((u : ℂ) ^ c - 1) := by
  unfold powBaseM1
  rw [powBase_ofComplex hu]
  simp only [CVal.ofComplex, Option.map_some, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, EReal.coe_sub, EReal.coe_one]

end CSpec

/-- A rounded value with the comparison `=` is exact. -/
theorem toVal_of_roundVal_eq {p : ℕ} [NeZero p] {mode : RoundingMode} {v : Option EReal} (h : (roundVal p mode v).2 = .eq) :
    (roundVal p mode v).1.toVal = v := by
  cases v with
  | none => rfl
  | some e =>
    induction e using EReal.rec with
    | bot => rw [roundVal_bot]; rfl
    | top => rw [roundVal_top]; rfl
    | coe x =>
      obtain ⟨h1, h2⟩ := roundVal_coe p mode x
      rw [h2, compare_eq_iff_eq] at h
      rw [h1, h]

theorem exactM1_eq {x : AzBigExpFloat} {v : Option EReal} (hx : x.toVal = v) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    exactM1 x p mode = roundVal p mode (v.map fun a => a - 1) := by
  subst hx
  unfold exactM1
  rw [subPrecRound_eq_liftVal₂]
  unfold liftVal₂
  rw [toVal_one']
  cases x.toVal with
  | none => rfl
  | some e =>
    induction e using EReal.rec with
    | bot => rfl
    | top => rfl
    | coe x => rfl

theorem setPrecRound_one_tag : (AzBigExpFloat.setPrecRound .one 2 .Nearest).2 = .eq := by
  rw [setPrecRound_eq_roundVal toVal_one', (roundVal_coe 2 .Nearest 1).2, RoundingTarget.val_round_of_mem _ .Nearest (one_mem_floatSet 2)]
  exact compare_eq_iff_eq.mpr rfl

/-- The real part of a power of `0` is exact. -/
theorem zero_pow_tag (z : AzComplexBigExpFloat) : (powPrecRound ⟨.zero, .zero⟩ z 2 2 .Nearest .Nearest).2.1 = .eq := by
  unfold powPrecRound
  split_ifs
  · rfl
  · unfold powRulePrecRound
    rw [dite_eq_right (by simp)]
    show (powPart false false ⟨.zero, .zero⟩ z 2 .Nearest).2 = .eq
    unfold powPart
    split_ifs with h1 h2 h3
    · simp at h2
    · exact setPrecRound_one_tag
    · simp [isZero] at h3
    · rfl

/-- The real part of `u^z` is exact if `u < 2` or `z` is not finite. -/
theorem powBase_re_exact {u : UInt64} {z : AzComplexBigExpFloat} (h : ¬ (2 ≤ u.toNat ∧ z.isFinite = true)) :
    (powBasePrecRound u z 2 2 .Nearest .Nearest).1.re.toVal = (CSpec.powBase u.toNat (toCVal z)).1 := by
  have e := gaussianRatPowPrecRound_eq 2 2 .Nearest .Nearest (baseRat u) z
  rw [toComplex_baseRat] at e
  have key : (gaussianRatPowPrecRound (baseRat u) z 2 2 .Nearest .Nearest).2.1 = .eq := by
    unfold gaussianRatPowPrecRound
    rw [dite_eq_right (by simp)]
    split_ifs with h0
    · exact zero_pow_tag z
    · have h0' : (baseRat u).toComplex ≠ 0 := (toComplex_eq_zero_iff _).not.mpr h0
      show (ratPowPart false (baseRat u) h0' z 2 .Nearest).2 = .eq
      unfold ratPowPart
      split_ifs with h1 h2 h3
      · have hu : u.toNat = 1 := by
          have h2 : ¬ 2 ≤ u.toNat := fun h2 => h ⟨h2, (isFinite_iff z).mpr h1⟩
          have h3 : u.toNat ≠ 0 := fun h3 => h0' (by rw [toComplex_baseRat, h3]; simp)
          omega
        rw [ratPowFloatPart_eq, toComplex_baseRat, hu, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow]
        show (roundVal 2 .Nearest (some ((1 : ℝ) : EReal))).2 = .eq
        rw [← setPrecRound_eq_roundVal toVal_one']
        exact setPrecRound_one_tag
      · simp at h3
      · exact setPrecRound_one_tag
      · rfl
  unfold powBasePrecRound
  rw [e] at key ⊢
  exact toVal_of_roundVal_eq key

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`u^z`**, for all `z`. -/
theorem powBasePrecRound_eq_liftC (u : UInt64) (z : AzComplexBigExpFloat) :
    powBasePrecRound u z pRe pIm mRe mIm = liftC (CSpec.powBase u.toNat) z pRe pIm mRe mIm := by
  unfold powBasePrecRound
  rw [gaussianRatPowPrecRound_eq, toComplex_baseRat]
  rfl

/-- **`u^z` is correctly rounded** for a finite `z`. -/
theorem powBasePrecRound_eq_roundC {u : UInt64} (hu : u.toNat ≠ 0) {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    powBasePrecRound u z pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ toComplex z) := by
  rw [powBasePrecRound_eq_liftC, liftC_finite (g := fun c => (u.toNat : ℂ) ^ c) hz (CSpec.powBase_ofComplex hu _)]

/-- **`u^w`** for all Gaussian rationals `w`. -/
theorem powBaseGaussianRatPrecRound_eq (u : UInt64) (w : AzGaussianRat) : powBaseGaussianRatPrecRound u w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.powBase u.toNat (CVal.ofComplex w.toComplex)) := by
  unfold powBaseGaussianRatPrecRound
  rw [gaussianRatPowGaussianRatPrecRound_eq, toComplex_baseRat]
  rfl

/-- **`u^w` is correctly rounded** for a Gaussian rational `w`. -/
theorem powBaseGaussianRatPrecRound_eq_roundC {u : UInt64} (hu : u.toNat ≠ 0) (w : AzGaussianRat) :
    powBaseGaussianRatPrecRound u w pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ w.toComplex) := by
  rw [powBaseGaussianRatPrecRound_eq, CSpec.powBase_ofComplex hu]
  rfl

/-- The real part of `u^(a + bi) − 1` in real numbers. -/
theorem powBase_sub_one_re {u : ℕ} (hu : 2 ≤ u) (a b : ℝ) :
    ((u : ℂ) ^ (⟨a, b⟩ : ℂ) - 1).re = (u : ℝ) ^ a * Real.cos (|b| * Real.log u) - 1 := by
  have h0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hc : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  have hl : 0 < Real.log u := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have h1 := partOf_cpow_parts false hc a b
  have h2 : ‖(u : ℂ)‖ = u := by simp
  have h3 : Complex.arg (u : ℂ) = 0 := by rw [← Complex.ofReal_natCast]; exact Complex.arg_ofReal_of_nonneg h0.le
  rw [h2, h3, zero_mul, sub_zero, zero_mul, add_zero, ← Real.rpow_def_of_pos h0] at h1
  rw [Complex.sub_re, Complex.one_re, show ((u : ℂ) ^ (⟨a, b⟩ : ℂ)).re = _ from h1]
  show _ * Real.cos (Real.log u * b) - 1 = _
  rw [← Real.cos_abs (Real.log u * b), abs_mul, abs_of_pos hl, mul_comm |b|]

theorem powBaseM1Re_eq (u : UInt64) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powBaseM1Re u z p mode = roundVal p mode (CSpec.powBaseM1 u.toNat (toCVal z)).1 := by
  have fin : 2 ≤ u.toNat → z.re.isFinite = true → z.im.isFinite = true → (CSpec.powBaseM1 u.toNat (toCVal z)).1
      = some (((u.toNat : ℝ) ^ fval z.re * Real.cos (|fval z.im| * Real.log u.toNat) - 1 : ℝ) : EReal) := fun h1 h2 h3 => by
    rw [toCVal_of_isFinite ((isFinite_iff z).mpr ⟨h2, h3⟩), CSpec.powBaseM1_ofComplex (by omega), ← powBase_sub_one_re h1]
    rfl
  unfold powBaseM1Re
  split_ifs with h h2
  · rw [powM1Round_eq (powM1Float_valid h.1 h.2.1 h.2.2), fin h.1 h.2.1 ((isNormal_iff_isFinite_ne_zero _).mp h.2.2).1]
  · have hz : fval z.im = 0 := by rw [fval_isZero h2.2.2]; rfl
    have hf : z.im.isFinite = true := by rw [fval_isZero h2.2.2]; rfl
    rw [fin h2.1 h2.2.1 hf, powBaseM1LimPrecRound_eq, toVal_of_isFinite h2.2.1, Spec.powBaseM1Opt_some, Spec.powBaseM1_coe,
      ite_eq_right (fun h => by omega), hz, abs_zero, zero_mul, Real.cos_zero, mul_one]
  · refine exactM1_eq (powBase_re_exact ?_) p mode
    rintro ⟨h3, h4⟩
    obtain ⟨h5, h6⟩ := (isFinite_iff z).mp h4
    cases hi : z.im with
    | nan => rw [hi] at h6; exact absurd h6 (by simp [AzBigExpFloat.isFinite])
    | infinity s => rw [hi] at h6; exact absurd h6 (by simp [AzBigExpFloat.isFinite])
    | zero => exact h2 ⟨h3, h5, by rw [hi]; rfl⟩
    | finite s e q m v => exact h ⟨h3, h5, by rw [hi]; rfl⟩

/-- **`u^z − 1`**, for all `z`. -/
theorem powBaseM1PrecRound_eq_liftC (u : UInt64) (z : AzComplexBigExpFloat) :
    powBaseM1PrecRound u z pRe pIm mRe mIm = liftC (CSpec.powBaseM1 u.toNat) z pRe pIm mRe mIm := by
  unfold powBaseM1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), powBaseM1Re_eq, powBasePrecRound_eq_liftC]
  rfl

/-- **`u^z − 1` is correctly rounded** for a finite `z`. -/
theorem powBaseM1PrecRound_eq_roundC {u : UInt64} (hu : u.toNat ≠ 0) {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    powBaseM1PrecRound u z pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ toComplex z - 1) := by
  rw [powBaseM1PrecRound_eq_liftC, liftC_finite (g := fun c => (u.toNat : ℂ) ^ c - 1) hz (CSpec.powBaseM1_ofComplex hu _)]

theorem powBaseM1RatRe_eq (u : UInt64) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powBaseM1RatRe u w p mode = roundVal p mode (CSpec.powBaseM1 u.toNat (CVal.ofComplex w.toComplex)).1 := by
  have fin : 2 ≤ u.toNat → (CSpec.powBaseM1 u.toNat (CVal.ofComplex w.toComplex)).1
      = some (((u.toNat : ℝ) ^ (AzRat.toRat w.re : ℝ) * Real.cos (|(AzRat.toRat w.im : ℝ)| * Real.log u.toNat) - 1 : ℝ) : EReal) := fun h1 => by
    rw [CSpec.powBaseM1_ofComplex (by omega), ← powBase_sub_one_re h1]
    rfl
  unfold powBaseM1RatRe
  split_ifs with hu hb
  · rw [fin hu, powBaseM1RatLimPrecRound_eq, Spec.powBaseM1_coe, ite_eq_right (fun h => by omega), coe_toRat_eq_zero_of_num_eq_zero w.im hb, abs_zero,
      zero_mul, Real.cos_zero, mul_one]
  · rw [powM1Round_eq (powM1Rat_valid hu hb), fin hu]
  · refine exactM1_eq ?_ p mode
    have e := powBaseGaussianRatPrecRound_eq 2 2 .Nearest .Nearest u w
    have key : (powBaseGaussianRatPrecRound u w 2 2 .Nearest .Nearest).2.1 = .eq := by
      unfold powBaseGaussianRatPrecRound gaussianRatPowGaussianRatPrecRound
      rw [dite_eq_right (by simp)]
      split_ifs with h0
      · exact zero_pow_tag _
      · have h0' : (baseRat u).toComplex ≠ 0 := (toComplex_eq_zero_iff _).not.mpr h0
        have h1 : u.toNat = 1 := by
          have h3 : u.toNat ≠ 0 := fun h3 => h0' (by rw [toComplex_baseRat, h3]; simp)
          omega
        show (powRatPart false (baseRat u) w h0' 2 .Nearest).2 = .eq
        rw [powRatPart_eq, toComplex_baseRat, h1, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow]
        show (roundVal 2 .Nearest (some ((1 : ℝ) : EReal))).2 = .eq
        rw [← setPrecRound_eq_roundVal toVal_one']
        exact setPrecRound_one_tag
    rw [e] at key ⊢
    exact toVal_of_roundVal_eq key

/-- **`u^w − 1`** for all Gaussian rationals `w`. -/
theorem powBaseM1GaussianRatPrecRound_eq (u : UInt64) (w : AzGaussianRat) : powBaseM1GaussianRatPrecRound u w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.powBaseM1 u.toNat (CVal.ofComplex w.toComplex)) := by
  unfold powBaseM1GaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), powBaseM1RatRe_eq, powBaseGaussianRatPrecRound_eq]
  rfl

/-- **`u^w − 1` is correctly rounded** for a Gaussian rational `w`. -/
theorem powBaseM1GaussianRatPrecRound_eq_roundC {u : UInt64} (hu : u.toNat ≠ 0) (w : AzGaussianRat) :
    powBaseM1GaussianRatPrecRound u w pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((u.toNat : ℂ) ^ w.toComplex - 1) := by
  rw [powBaseM1GaussianRatPrecRound_eq, CSpec.powBaseM1_ofComplex hu]
  rfl

end

end Azurite.AzComplexBigExpFloat
