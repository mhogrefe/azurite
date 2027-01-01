/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Gudermannian
public import Azurite.AzBigExpFloat.Equiv.CosRat
public import Azurite.AzBigExpFloat.Equiv.Pi
public import Azurite.Texts.DLMF.Chapter4.Section23Gudermannian

@[expose] public section

/-!
# The complex Gudermannian function and its inverse: correctness

* `gdPrecRound_eq_liftC`, `gdInvPrecRound_eq_liftC`: for **all** `z` the results are the correct roundings of `CSpec.gd` and `CSpec.gdInv`,
  which are the functions with the special values of `Gudermannian.lean`;
* `gdPrecRound_eq_roundC`, `gdInvPrecRound_eq_roundC`: for a finite `z` these are `cgd z = 2 arctan (tanh (z/2))` and
  `cgdInv z = 2 arctanh (tan (z/2))` with both parts correctly rounded;
* `cgd_ofReal`, `cgdInv_ofReal`: `cgd` and `cgdInv` extend the real functions, `cgdInv` that on `(−π/2, π/2)`;
* `gdGaussianRatPrecRound_eq_roundC`, `gdInvGaussianRatPrecRound_eq_roundC`: the same for Gaussian rationals.
-/

namespace Azurite

/-- `gd` is the real function on the real line. -/
theorem cgd_ofReal (x : ℝ) : cgd x = ((DLMF.gd x : ℝ) : ℂ) := by
  have hc : Complex.cosh ((⟨x, 0⟩ : ℂ) / 2) ≠ 0 := by
    rw [show (⟨x, 0⟩ : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by rw [Complex.ofReal_div, Complex.ofReal_ofNat]; rfl, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [show (x : ℂ) = ⟨x, 0⟩ from rfl, cgd_eq (Or.inr (by rw [Real.cos_zero]; exact one_ne_zero)) hc, gdLog_zero,
    gdArg_of_cos_pos (by rw [Real.cos_zero]; exact one_pos), Real.cos_zero, div_one]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := DLMF.gd_trig x
  have : Real.arctan (Real.sinh x) = DLMF.gd x := by
    rw [← Real.arctan_tan h1 h2, Real.tan_eq_sin_div_cos, h3, h4, Real.tanh_eq_sinh_div_cosh, div_div_div_cancel_right₀ (Real.cosh_pos x).ne', div_one]
  rw [this]; rfl

/-- `gd⁻¹` is the real function on `(−π/2, π/2)`. -/
theorem cgdInv_ofReal {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : cgdInv x = ((DLMF.gdInv x : ℝ) : ℂ) := by
  have hc0 := Real.cos_pos_of_mem_Ioo hx
  have hc : Complex.cosh ((⟨0, x⟩ : ℂ) / 2) ≠ 0 := by
    have hx2 : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    rw [show (⟨0, x⟩ : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) * Complex.I by
      rw [show (⟨0, x⟩ : ℂ) = (x : ℂ) * Complex.I by apply Complex.ext <;> simp]; push_cast; ring, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hx2.ne'
  rw [show (x : ℂ) = ⟨x, 0⟩ from rfl, cgdInv_eq (Or.inr hc0.ne') hc, gdArg_zero, ite_eq_right (not_lt.mpr hc0.le), gdLog_eq, Real.cosh_zero,
    div_one, DLMF.gdInv_eq_artanh hx, Real.artanh_eq_half_log ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩, one_div_mul_eq_div]
  rfl

end Azurite

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- The real part of `gd v`: `±π/2` for `a = ±∞`. -/
noncomputable def gdRe (v : CVal) : Option EReal :=
  if v.1 = some ⊤ then some ((Real.pi / 2 : ℝ) : EReal)
  else if v.1 = some ⊥ then some ((-(Real.pi / 2) : ℝ) : EReal)
  else if IsFin v then some ((gdArg (val v).re (val v).im : ℝ) : EReal)
  else none

open Classical in
/-- The imaginary part of `gd v`: `0` for `b = 0` and for `a = ±∞`. -/
noncomputable def gdIm (v : CVal) : Option EReal :=
  if v.2 = some 0 ∨ v.1 = some ⊤ ∨ v.1 = some ⊥ then some 0
  else if IsFin v then some ((gdLog (val v).re (val v).im : ℝ) : EReal)
  else none

/-- `gd v`. -/
noncomputable def gd (v : CVal) : CVal := (gdRe v, gdIm v)

/-- `gd⁻¹ v`. -/
noncomputable def gdInv (v : CVal) : CVal := (gdIm (v.2, v.1), gdRe (v.2, v.1))

end CSpec

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-- A two-bit rounding has the sign of the number. -/
theorem isNegative_two (c : ℝ) : (roundVal 2 .Nearest (some (c : EReal))).1.isNegative = true ↔ c < 0 := by
  obtain ⟨v, hv, h⟩ := roundVal_nearest_abs 2 c
  rw [AzComplexBigExpFloat.isNegative_iff hv, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have e : 2 * |c| * (1 / 2 : ℝ) ^ 2 = |c| / 2 := by ring
  rw [e] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · intro h3
    by_contra h4
    rw [abs_of_nonneg (not_lt.mp h4)] at h1
    linarith [not_lt.mp h4]
  · intro h3
    rw [abs_of_neg h3] at h2
    linarith

theorem cosNeg_iff {y : AzBigExpFloat} (hy : y.isFinite = true) : cosNeg y = true ↔ Real.cos (fval y) < 0 := by
  unfold cosNeg
  rw [Bool.and_eq_true]
  have hn : (AzBigExpFloat.cosPrecRound y 2 .Nearest).1.isNegative = true ↔ Real.cos (fval y) < 0 := by
    rw [show (AzBigExpFloat.cosPrecRound y 2 .Nearest).1 = (roundVal 2 .Nearest (some ((Real.cos (fval y) : ℝ) : EReal))).1 by
      rw [cosPrecRound_eq_liftVal, liftVal, toVal_of_isFinite hy, Option.bind_some, Spec.cos_coe]]
    exact isNegative_two _
  rw [hn]
  refine ⟨fun h => h.2, fun h => ⟨isNormal_of_finite hy ?_, h⟩⟩
  by_contra hz
  rw [Bool.not_eq_false] at hz
  rw [fval_isZero hz, fval_zero', Real.cos_zero] at h
  linarith

theorem gdZero_eq (neg : Bool) {y : ℝ} (h : neg = true ↔ Real.cos y < 0) :
    (if neg then piPrecRound p mode else (.zero, .eq)) = roundVal p mode (some ((gdArg 0 y : ℝ) : EReal)) := by
  rw [gdArg_zero]
  by_cases hc : Real.cos y < 0
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc, piPrecRound_eq_liftVal₀]; rfl
  · rw [ite_eq_right (fun h' => hc (h.mp h')), ite_eq_right hc, EReal.coe_zero, roundVal_zero]

theorem signed_gdArg {x : ℝ} (hx : x ≠ 0) (y : ℝ) : (if x < 0 then -gdArg |x| y else gdArg |x| y) = gdArg x y := by
  split_ifs with h
  · rw [abs_of_neg h, gdArg_neg hx, neg_neg]
  · rw [abs_of_nonneg (not_lt.mp h)]

theorem gdArgPart_eq (x y : AzBigExpFloat) : gdArgPart x y p mode = roundVal p mode (CSpec.gdRe (x.toVal, y.toVal)) := by
  unfold gdArgPart CSpec.gdRe
  by_cases hi : x.isInfinite = true
  · obtain ⟨s, rfl⟩ : ∃ s, x = .infinity s := by cases x <;> simp_all [AzBigExpFloat.isInfinite]
    rw [ite_eq_left hi, signedPi_eq]
    cases s <;> simp [AzBigExpFloat.isNegative]
  rw [ite_eq_right hi]
  have ht : x.toVal ≠ some ⊤ ∧ x.toVal ≠ some ⊥ := by
    cases x with
    | nan => simp
    | infinity s => simp [AzBigExpFloat.isInfinite] at hi
    | zero => simp
    | finite s e q m hv => rw [toVal_of_isFinite rfl]; simp
  dsimp only
  rw [ite_eq_right ht.1, ite_eq_right ht.2]
  by_cases hf : x.isFinite = true ∧ y.isFinite = true
  · rw [ite_eq_left ((finite_parts x y).mpr hf), val_parts hf.1 hf.2]
    dsimp only
    by_cases hz : x.isZero = true
    · have hn : ¬(x.isNormal = true ∧ y.isFinite = true) := fun h => by rw [fval_isZero hz] at h; exact absurd h.1 (by simp [AzBigExpFloat.isNormal])
      rw [dite_eq_right hn, ite_eq_left (by rw [hz, hf.2]; rfl), fval_isZero hz, fval_zero']
      exact gdZero_eq p mode _ (cosNeg_iff hf.2)
    · have hn : x.isNormal = true := isNormal_of_finite hf.1 (by simpa using hz)
      rw [dite_eq_left ⟨hn, hf.2⟩]
      obtain ⟨q, r, hd, hq, hr⟩ := gdArgData_float hn hf.2
      rw [signedBy_eq p mode (v := gdArg |fval x| (fval y)) (fun m => by rw [hq, hr]; exact gdArgRound_eq p m hd),
        ← signed_gdArg (fval_normal_ne_zero hn) (fval y)]
      congr 3
      by_cases h : fval x < 0
      · rw [ite_eq_left ((isNegative_finite hf.1).mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ((isNegative_finite hf.1).mp h')), ite_eq_right h]
  · rw [ite_eq_right (fun h => hf ((finite_parts x y).mp h)), dite_eq_right, ite_eq_right]
    · rw [roundVal_none]
    · intro h
      rw [Bool.and_eq_true] at h
      exact hf ⟨by rw [fval_isZero h.1]; rfl, h.2⟩
    · exact fun h => hf ⟨((isNormal_iff_isFinite_ne_zero x).mp h.1).1, h.2⟩

theorem gdLogPart_eq (x y : AzBigExpFloat) : gdLogPart x y p mode = roundVal p mode (CSpec.gdIm (x.toVal, y.toVal)) := by
  unfold gdLogPart CSpec.gdIm
  have hi : x.isInfinite = true ↔ x.toVal = some ⊤ ∨ x.toVal = some ⊥ := by
    cases x with
    | nan => simp [AzBigExpFloat.isInfinite]
    | infinity s => cases s <;> simp [AzBigExpFloat.isInfinite]
    | zero => simp [AzBigExpFloat.isInfinite]
    | finite s e q m hv => rw [toVal_of_isFinite rfl]; simp [AzBigExpFloat.isInfinite]
  have h0 : (y.isZero || x.isInfinite) = true ↔ y.toVal = some 0 ∨ x.toVal = some ⊤ ∨ x.toVal = some ⊥ := by
    rw [Bool.or_eq_true, isZero_iff_toVal, hi]
  dsimp only
  by_cases hc : (y.isZero || x.isInfinite) = true
  · rw [ite_eq_left hc, ite_eq_left (h0.mp hc), roundVal_zero]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (h0.mpr h))]
    rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hc
    by_cases hf : x.isFinite = true ∧ y.isFinite = true
    · have hn := isNormal_of_finite hf.2 hc.1
      rw [dite_eq_left ⟨hf.1, hn⟩, ite_eq_left ((finite_parts x y).mpr hf), val_parts hf.1 hf.2]
      obtain ⟨q, r, hd, hq, hr⟩ := gdLogData_float hf.1 hn
      dsimp only
      rw [hq, hr]
      exact gdLogRound_eq p mode hd
    · rw [ite_eq_right (fun h => hf ((finite_parts x y).mp h)),
        dite_eq_right (fun h => hf ⟨h.1, ((isNormal_iff_isFinite_ne_zero y).mp h.2).1⟩), roundVal_none]

/-- **`gd z`** is the lift of `CSpec.gd`, for all operands. -/
theorem gdPrecRound_eq_liftC (z : AzComplexBigExpFloat) : gdPrecRound z pRe pIm mRe mIm = liftC CSpec.gd z pRe pIm mRe mIm := by
  unfold gdPrecRound liftC CSpec.gd roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), gdArgPart_eq, gdLogPart_eq]
  rfl

/-- **`gd⁻¹ z`** is the lift of `CSpec.gdInv`, for all operands. -/
theorem gdInvPrecRound_eq_liftC (z : AzComplexBigExpFloat) : gdInvPrecRound z pRe pIm mRe mIm = liftC CSpec.gdInv z pRe pIm mRe mIm := by
  unfold gdInvPrecRound liftC CSpec.gdInv roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), gdArgPart_eq, gdLogPart_eq]
  rfl

theorem gdParts_ofComplex (a b : ℝ) : CSpec.gdRe (some (a : EReal), some (b : EReal)) = some ((gdArg a b : ℝ) : EReal) ∧
    CSpec.gdIm (some (a : EReal), some (b : EReal)) = some ((gdLog a b : ℝ) : EReal) := by
  have hf := CSpec.isFin_ofComplex ⟨a, b⟩
  have hv := CSpec.val_ofComplex ⟨a, b⟩
  unfold CVal.ofComplex at hf hv
  dsimp only at hf hv
  unfold CSpec.gdRe CSpec.gdIm
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left hf, ite_eq_left hf, hv]
  refine ⟨rfl, ?_⟩
  split_ifs with h
  · have hb : b = 0 := by simpa using h
    rw [hb, gdLog_zero, EReal.coe_zero]
  · rfl

/-- **`gd z` is correctly rounded** for a finite `z`. -/
theorem gdPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    gdPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (cgd (toComplex z)) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  obtain ⟨q, hq⟩ := exists_rat_fval h1
  obtain ⟨r, hr⟩ := exists_rat_fval h2
  have e : cgd (toComplex z) = ⟨gdArg (fval z.re) (fval z.im), gdLog (fval z.re) (fval z.im)⟩ :=
    cgd_eq (Or.inr (by rw [hr]; exact cos_ratCast_ne_zero r)) (by rw [hq, hr]; exact cosh_half_ne_zero q r)
  obtain ⟨g1, g2⟩ := gdParts_ofComplex (fval z.re) (fval z.im)
  rw [gdPrecRound_eq_liftC, liftC_finite (g := cgd) hz]
  rw [e]
  exact Prod.ext g1 g2

/-- **`gd⁻¹ z` is correctly rounded** for a finite `z`. -/
theorem gdInvPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    gdInvPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (cgdInv (toComplex z)) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  obtain ⟨q, hq⟩ := exists_rat_fval h1
  obtain ⟨r, hr⟩ := exists_rat_fval h2
  have e : cgdInv (toComplex z) = ⟨gdLog (fval z.im) (fval z.re), gdArg (fval z.im) (fval z.re)⟩ :=
    cgdInv_eq (Or.inr (by rw [hq]; exact cos_ratCast_ne_zero q)) (by rw [hq, hr]; exact cosh_half_ne_zero r q)
  obtain ⟨g1, g2⟩ := gdParts_ofComplex (fval z.im) (fval z.re)
  rw [gdInvPrecRound_eq_liftC, liftC_finite (g := cgdInv) hz]
  rw [e]
  exact Prod.ext g2 g1

/-! ### Gaussian rationals -/

theorem gdArgRatPart_eq (x y : AzRat) :
    gdArgRatPart x y p mode = roundVal p mode (some ((gdArg (AzRat.toRat x : ℝ) (AzRat.toRat y : ℝ) : ℝ) : EReal)) := by
  unfold gdArgRatPart
  split_ifs with hx hc
  · rw [toRat_num_zero hx, ← gdZero_eq p mode true (y := (AzRat.toRat y : ℝ)), ite_eq_left rfl]
    rw [cosRatPrecRound_eq, Spec.cos_coe, isNegative_two] at hc
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · rw [toRat_num_zero hx, ← gdZero_eq p mode false (y := (AzRat.toRat y : ℝ)), ite_eq_right Bool.false_ne_true]
    rw [cosRatPrecRound_eq, Spec.cos_coe, isNegative_two] at hc
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h hc⟩
  · have hx0 : (AzRat.toRat x : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero hx
    rw [signedBy_eq p mode (v := gdArg |(AzRat.toRat x : ℝ)| (AzRat.toRat y : ℝ)) (fun m => by
      rw [← Rat.cast_abs]; exact gdArgRound_eq p m (gdArgData_rat y hx)), ← signed_gdArg hx0 (AzRat.toRat y : ℝ)]
    congr 3
    by_cases h : (AzRat.toRat x : ℝ) < 0
    · rw [ite_eq_left ((not_sign_iff x).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((not_sign_iff x).mp h')), ite_eq_right h]

theorem gdLogRatPart_eq (x y : AzRat) :
    gdLogRatPart x y p mode = roundVal p mode (some ((gdLog (AzRat.toRat x : ℝ) (AzRat.toRat y : ℝ) : ℝ) : EReal)) := by
  unfold gdLogRatPart
  split_ifs with hy
  · rw [toRat_num_zero hy, gdLog_zero, EReal.coe_zero, roundVal_zero]
  · exact gdLogRound_eq p mode (gdLogData_rat x hy)

/-- **`gd w` is correctly rounded** for every Gaussian rational `w`. -/
theorem gdGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) :
    gdGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (cgd w.toComplex) := by
  have e : cgd w.toComplex = ⟨gdArg (AzRat.toRat w.re : ℝ) (AzRat.toRat w.im : ℝ), gdLog (AzRat.toRat w.re : ℝ) (AzRat.toRat w.im : ℝ)⟩ :=
    cgd_eq (Or.inr (cos_ratCast_ne_zero _)) (cosh_half_ne_zero _ _)
  unfold gdGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), roundC_eq, e, gdArgRatPart_eq, gdLogRatPart_eq]

/-- **`gd⁻¹ w` is correctly rounded** for every Gaussian rational `w`. -/
theorem gdInvGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) :
    gdInvGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (cgdInv w.toComplex) := by
  have e : cgdInv w.toComplex = ⟨gdLog (AzRat.toRat w.im : ℝ) (AzRat.toRat w.re : ℝ), gdArg (AzRat.toRat w.im : ℝ) (AzRat.toRat w.re : ℝ)⟩ :=
    cgdInv_eq (Or.inr (cos_ratCast_ne_zero _)) (cosh_half_ne_zero _ _)
  unfold gdInvGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), roundC_eq, e, gdArgRatPart_eq, gdLogRatPart_eq]

end

end Azurite.AzComplexBigExpFloat
