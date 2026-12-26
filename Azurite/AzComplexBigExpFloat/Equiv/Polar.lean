/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Polar
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Equiv.Hypot
public import Azurite.AzBigExpFloat.Equiv.Atan2Pi
public import Azurite.AzBigExpFloat.Equiv.Atan2RatWithPeriod

@[expose] public section

/-!
# Correctness of the absolute value, the argument and the polar form on `AzComplexBigExpFloat`

For **all** operands each function is the correct rounding of its specification:

* `absPrecRound_eq` (`CSpec.abs`), `argPrecRound_eq`, `argWithPeriodPrecRound_eq`, `argPiPrecRound_eq`
  (`atan2` of the parts), and the polar forms, which are pairs of these;
* `fromPolarFormUnitPrecRound_eq` (`CSpec.fromPolar`) and `fromPolarFormUnitRatPrecRound_eq`.

For a finite `z` the absolute value and the argument are `‖z‖` and `Complex.arg z`
(`absPrecRound_eq_roundVal`, `argPrecRound_eq_roundVal`), and for finite `r` and `θ` the conversion from
polar form is `r e^(iθ)` (`fromPolarFormPrecRound_eq_roundC`, `fromPolarFormRatPrecRound_eq_roundC`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- `|a + bi|`: `+∞` for an infinity, even if the other part is undefined. -/
noncomputable def abs (v : CVal) : Option EReal :=
  if IsInf v then some ⊤ else v.1.bind fun a => v.2.bind fun b => Spec.hypot a b

open Classical in
/-- The product of an extended real and a cosine or sine: `0` for a zero `c`, whatever `r` is. -/
noncomputable def mulTrig (r : Option EReal) (c : ℝ) : Option EReal :=
  if c = 0 then some 0 else r.map (· * (c : EReal))

open Classical in
/-- `r cos x + (r sin x) i`, for an angle `x` in radians that may be undefined. -/
noncomputable def fromPolar (r : Option EReal) (x : Option ℝ) : CVal :=
  match x with
  | some x => (mulTrig r (Real.cos x), mulTrig r (Real.sin x))
  | none =>
    if r = some 0 then (some 0, some 0) else if r = some ⊤ ∨ r = some ⊥ then (r, none) else (none, none)

/-- An angle in the unit `κ`, in radians. -/
noncomputable def toRadians (κ : AngleUnit) (a : ℝ) : ℝ :=
  match κ with
  | none => a
  | some u => 2 * Real.pi * a / u.toNat

open Classical in
/-- The angle `θ`, in the unit `κ`, in radians; undefined for `θ = ±∞` and for the period `0`. -/
noncomputable def angle (κ : AngleUnit) (θ : Option EReal) : Option ℝ :=
  θ.bind fun a => if a = ⊤ ∨ a = ⊥ ∨ κ = some 0 then none else some (toRadians κ a.toReal)

end CSpec

/-! ### Absolute value and argument -/

section

variable (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)

/-- **`|z|`** is the lift of `CSpec.abs`. -/
theorem absPrecRound_eq : absPrecRound z p mode = liftCR CSpec.abs z p mode := by
  unfold absPrecRound liftCR CSpec.abs
  by_cases h : z.isInfinite = true
  · rw [ite_eq_left h, ite_eq_left ((isInf_toCVal z).mpr h)]
    exact (roundVal_of_toVal p mode (infinity true) ⊤ (Or.inr rfl) rfl).symm
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isInf_toCVal z).mp h')), hypotPrecRound_eq_liftVal₂]
    rfl

/-- **`|z|` is correctly rounded.** -/
theorem absPrecRound_eq_roundVal (hz : z.isFinite = true) :
    absPrecRound z p mode = roundVal p mode (some ((‖toComplex z‖ : ℝ) : EReal)) := by
  rw [absPrecRound_eq, liftCR, toCVal_of_isFinite hz, CSpec.abs, ite_eq_right (CSpec.not_isInf_ofComplex _)]
  simp only [CVal.ofComplex, Option.bind_some, Spec.hypot_coe_coe]
  rw [Complex.norm_def, Complex.normSq_apply, sq, sq]

/-- **The argument of `z`** is `atan2` of its parts. -/
theorem argPrecRound_eq : argPrecRound z p mode = liftVal₂ Spec.atan2 z.im z.re p mode :=
  atan2PrecRound_eq_liftVal₂ _ _ _ _

/-- **The argument of `z` is correctly rounded.** -/
theorem argPrecRound_eq_roundVal (hz : z.isFinite = true) :
    argPrecRound z p mode = roundVal p mode (some ((Complex.arg (toComplex z) : ℝ) : EReal)) := by
  obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hz
  rw [argPrecRound_eq, liftVal₂, toVal_of_isFinite h1, toVal_of_isFinite h2, Option.bind_some,
    Option.bind_some, Spec.atan2_coe_coe]
  rfl

/-- **The argument of `z` in `u`ths of a turn.** -/
theorem argWithPeriodPrecRound_eq (u : UInt64) : argWithPeriodPrecRound z u p mode
    = roundVal p mode (z.im.toVal.bind fun b => z.re.toVal.bind fun a =>
        Spec.atan2WithPeriod b a u.toNat) :=
  atan2WithPeriodPrecRound_eq _ _ _ _ _

/-- **The argument of `z` in half turns.** -/
theorem argPiPrecRound_eq : argPiPrecRound z p mode = liftVal₂ Spec.atan2Pi z.im z.re p mode :=
  atan2PiPrecRound_eq_liftVal₂ _ _ _ _

variable (w : AzGaussianRat)

/-- **The argument of `w` in `u`ths of a turn.** -/
theorem argWithPeriodGaussianRatPrecRound_eq (u : UInt64) : argWithPeriodGaussianRatPrecRound w u p mode
    = roundVal p mode (some ((Complex.arg w.toComplex * u.toNat / (2 * Real.pi) : ℝ) : EReal)) := by
  unfold argWithPeriodGaussianRatPrecRound
  rw [atan2RatWithPeriodPrecRound_eq, Spec.atan2WithPeriod_of (Spec.atan2_coe_coe _ _)]
  rfl

/-- **The argument of `w` in half turns.** -/
theorem argPiGaussianRatPrecRound_eq : argPiGaussianRatPrecRound w p mode
    = roundVal p mode (some ((Complex.arg w.toComplex / Real.pi : ℝ) : EReal)) := by
  unfold argPiGaussianRatPrecRound
  rw [atan2PiRatPrecRound_eq, Spec.atan2Pi_coe_coe]
  rfl

end

/-! ### From polar form -/

theorem den_eq_zero_iff (κ : AngleUnit) : κ.den = 0 ↔ κ = some 0 := by
  cases κ with
  | none => simp [AngleUnit.den]
  | some u =>
    simp only [AngleUnit.den, Option.some.injEq]
    constructor
    · intro h
      have h' : u.toNat = 0 := by rw [← AzNat.toNat_ofNat u.toNat, h, AzNat.toNat_zero]
      exact UInt64.toNat_inj.mp h'
    · rintro rfl
      exact AzNat.toNat_injective (by rw [AzNat.toNat_ofNat, AzNat.toNat_zero]; rfl)

/-- The angle `± m 2^E / (d u)` in the unit `κ`, `u` the number of units in a turn. -/
theorem trigFn_unit (κ : AngleUnit) (sn : Bool) (a : ℝ) :
    trigFn κ.isSome sn (a / κ.den.toNat) = 
      if sn then Real.sin (CSpec.toRadians κ a) else Real.cos (CSpec.toRadians κ a) := by
  cases κ with
  | none => simp [trigFn, AngleUnit.den, CSpec.toRadians]
  | some u =>
    simp only [trigFn, AngleUnit.den, CSpec.toRadians, Option.isSome_some, ↓reduceIte, AzNat.toNat_ofNat, mul_div_assoc]

theorem trigFn_neg (turn sn : Bool) (t : ℝ) :
    trigFn turn sn (-t) = (if sn then -1 else 1) * trigFn turn sn t := by
  cases turn <;> cases sn <;> simp [trigFn]

/-- The specification of a part: `sn` for the imaginary part. -/
noncomputable def polarPartSpec (sn : Bool) (r : Option EReal) (x : Option ℝ) : Option EReal :=
  if sn then (CSpec.fromPolar r x).2 else (CSpec.fromPolar r x).1

theorem toVal_polarUndefined (sn : Bool) (r : AzBigExpFloat) :
    (polarUndefined sn r).toVal = polarPartSpec sn r.toVal none := by
  unfold polarPartSpec CSpec.fromPolar
  cases r with
  | nan => cases sn <;> simp [polarUndefined]
  | zero => cases sn <;> simp [polarUndefined]
  | infinity b => cases b <;> cases sn <;> simp [polarUndefined]
  | finite s e q m hv =>
    have h := finiteVal_ne_zero s e hv
    cases sn <;> simp [polarUndefined, h]

theorem roundVal_undefined (sn : Bool) (r : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ((polarUndefined sn r, .eq) : AzBigExpFloat × Ordering)
      = roundVal p mode (polarPartSpec sn r.toVal none) := by
  rw [← toVal_polarUndefined]
  have key : ∀ x : AzBigExpFloat, x.isNormal = false → ((x, .eq) : AzBigExpFloat × Ordering)
      = roundVal p mode x.toVal := fun x hx => by
    cases x with
    | nan => rfl
    | zero => rw [toVal_zero, roundVal_zero]
    | infinity b => exact (roundVal_inf p mode b).symm
    | finite _ _ _ _ _ => simp [isNormal] at hx
  apply key
  cases r with
  | infinity b => cases sn <;> rfl
  | _ => rfl

/-- `r cos x`, or `r sin x`, for `r` not finite and nonzero, from the sign of the cosine or sine. -/
theorem polarSpecial_eq {n v : AzBigExpFloat} (hn : n.isNormal = false) {c : ℝ}
    (hv : v = (roundVal 2 .Nearest (some ((c : ℝ) : EReal))).1) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ((polarSpecial n v, .eq) : AzBigExpFloat × Ordering)
      = roundVal p mode (CSpec.mulTrig n.toVal c) := by
  obtain ⟨w, hw, h1⟩ := roundVal_nearest_abs 2 c
  rw [← hv] at hw
  have h1' : |w - c| ≤ |c| / 2 := by linarith
  unfold CSpec.mulTrig
  by_cases hc : c = 0
  · have hw0 : w = 0 := by
      rw [hc, abs_zero, zero_div, sub_zero] at h1'; exact abs_eq_zero.mp (le_antisymm h1' (abs_nonneg _))
    have hv0 : v = .zero := eq_zero_of_toVal_eq_zero (by rw [hw, hw0])
    rw [ite_eq_left hc, hv0, roundVal_zero]; rfl
  · have hw0 : v.isZero = false := by
      cases v with
      | zero =>
        rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hw
        rw [← hw, zero_sub, abs_neg] at h1'
        have := abs_pos.mpr hc
        linarith
      | _ => rfl
    have hs : v.isPositive = decide (0 < c) := by
      have h2 := toVal_sign_of_isPositive hw
      obtain ⟨h3, h4⟩ := abs_le.mp h1'
      by_cases hc0 : 0 < c
      · rw [abs_of_pos hc0] at h3
        rw [decide_eq_true hc0]
        by_contra h5
        have := h2.2 (by simpa using h5)
        linarith
      · have hc1 : c < 0 := lt_of_le_of_ne (not_lt.mp hc0) hc
        rw [abs_of_neg hc1] at h4
        rw [decide_eq_false hc0]
        by_contra h5
        have := h2.1 (by simpa using h5)
        linarith
    rw [ite_eq_right hc]
    unfold polarSpecial
    rw [hw0, ite_eq_right Bool.false_ne_true]
    cases n with
    | nan => rfl
    | zero => rw [toVal_zero, Option.map_some, zero_mul, roundVal_zero]
    | infinity b =>
      rw [hs, toVal_infinity, Option.map_some]
      have h3 : (if b = true then (⊤ : EReal) else ⊥) * (c : EReal)
          = if (b == decide (0 < c)) = true then ⊤ else ⊥ := by
        rcases lt_or_gt_of_ne hc with h | h
        · cases b <;> simp [h.not_gt, EReal.bot_mul_coe_of_neg h, EReal.top_mul_coe_of_neg h]
        · cases b <;> simp [h, EReal.bot_mul_coe_of_pos h, EReal.top_mul_coe_of_pos h]
      rw [h3, roundVal_inf]
    | finite _ _ _ _ _ => simp [isNormal] at hn

theorem polarPartSpec_some (sn : Bool) (r : Option EReal) (x : ℝ) : polarPartSpec sn r (some x)
    = CSpec.mulTrig r (if sn then Real.sin x else Real.cos x) := by cases sn <;> rfl

theorem mulTrig_coe (a c : ℝ) :
    CSpec.mulTrig (some ((a : ℝ) : EReal)) c = some ((a * c : ℝ) : EReal) := by
  unfold CSpec.mulTrig
  split_ifs with h
  · rw [h, mul_zero, EReal.coe_zero]
  · rw [Option.map_some, EReal.coe_mul]

theorem mulTrig_neg (r : AzBigExpFloat) (c : ℝ) :
    CSpec.mulTrig (-r).toVal c = CSpec.mulTrig r.toVal (-c) := by
  unfold CSpec.mulTrig
  rw [toVal_neg]
  by_cases h : c = 0
  · rw [ite_eq_left h, ite_eq_left (neg_eq_zero.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h), Option.map_map]
    congr 1
    funext a
    simp only [Function.comp]
    rw [EReal.neg_mul, EReal.coe_neg, mul_comm a (-_), EReal.neg_mul, mul_comm a]

theorem mulTrig_one (c : ℝ) : CSpec.mulTrig (toVal .one) c = some ((c : ℝ) : EReal) := by
  rw [toVal_one', mulTrig_coe, one_mul]

/-- Rounding a float is rounding its value. -/
theorem roundVal_toVal (x : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    setPrecRound x p mode = roundVal p mode x.toVal := by
  cases x with
  | nan => rw [toVal_nan, roundVal_none]; simp [AzBigExpFloat.setPrecRound, NeZero.ne p]
  | infinity b =>
    rw [toVal_infinity, roundVal_inf]; simp [AzBigExpFloat.setPrecRound, NeZero.ne p]
  | zero => rw [toVal_zero, roundVal_zero]; simp [AzBigExpFloat.setPrecRound, NeZero.ne p]
  | finite s e q m hv => exact setPrecRound_eq_roundVal (toVal_finite s e q m hv) p mode

theorem fromPolarPart_eq (κ : AngleUnit) (sn : Bool) (r θ : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : fromPolarPart κ sn r θ p mode
      = roundVal p mode (polarPartSpec sn r.toVal (CSpec.angle κ θ.toVal)) := by
  unfold fromPolarPart
  by_cases hu : κ.den = 0
  · have h : CSpec.angle κ θ.toVal = none := by
      unfold CSpec.angle
      cases θ.toVal with
      | none => rfl
      | some a => rw [Option.bind_some, ite_eq_left (Or.inr (Or.inr ((den_eq_zero_iff κ).mp hu)))]
    rw [dite_eq_left hu, h, roundVal_undefined sn r p mode]
  rw [dite_eq_right hu]
  have hκ : κ ≠ some 0 := fun h => hu ((den_eq_zero_iff κ).mpr h)
  have hang : ∀ a : ℝ, CSpec.angle κ (some ((a : ℝ) : EReal)) = some (CSpec.toRadians κ a) := fun a => by
    unfold CSpec.angle
    rw [Option.bind_some, ite_eq_right (by simp [hκ]), EReal.toReal_coe]
  cases θ with
  | nan => exact roundVal_undefined sn r p mode
  | infinity b =>
    have h : CSpec.angle κ (toVal (infinity b)) = none := by
      unfold CSpec.angle
      rw [toVal_infinity, Option.bind_some, ite_eq_left (by cases b <;> simp)]
    rw [h, ← roundVal_undefined sn r p mode]
  | zero =>
    have h := hang 0
    rw [EReal.coe_zero] at h
    rw [toVal_zero, h, polarPartSpec_some]
    have h0 : CSpec.toRadians κ 0 = 0 := by cases κ <;> simp [CSpec.toRadians]
    rw [h0]
    cases sn with
    | true => simp only [↓reduceIte, Real.sin_zero, CSpec.mulTrig, roundVal_zero]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_zero, CSpec.mulTrig, one_ne_zero, EReal.coe_one,
        mul_one, Option.map_id']
      exact roundVal_toVal r p mode
  | finite s e q m hv =>
    rw [toVal_finite, hang, polarPartSpec_some, ← trigFn_unit]
    set E := e - (AzNat.ofNat m.size).toAzInt with hEdef
    have hE : E.toInt = e.toInt - m.size := by
      rw [hEdef, AzInt.toInt_sub, AzNat.toInt_toAzInt, AzNat.toNat_ofNat]
    have habs : |finiteVal s e m| / κ.den.toNat = angleVal m E κ.den := by
      rw [abs_finiteVal_eq, angleVal, hE]
    -- the sign of the angle goes to the factor for the sine
    have hsgn : CSpec.mulTrig r.toVal (trigFn κ.isSome sn (finiteVal s e m / κ.den.toNat))
        = CSpec.mulTrig (if (sn && !s) = true then -r else r).toVal
          (trigFn κ.isSome sn (angleVal m E κ.den)) := by
      rw [← habs]
      cases s with
      | true =>
        rw [abs_of_pos (finiteVal_true_pos e hv)]
        simp
      | false =>
        have h0 : finiteVal false e m < 0 := by
          rw [finiteVal_false]; exact neg_neg_of_pos (finiteVal_true_pos e hv)
        rw [abs_of_neg h0, neg_div, trigFn_neg]
        cases sn with
        | true => simp only [Bool.not_false, Bool.and_self, ↓reduceIte, mulTrig_neg, neg_one_mul, neg_neg]
        | false => simp
    rw [hsgn]
    dsimp only
    generalize (if (sn && !s) = true then -r else r) = n
    split_ifs with h1 h2
    · obtain rfl : n = .zero := by
        cases n <;> first | rfl | exact absurd h1 Bool.false_ne_true
      rw [toVal_zero, ← EReal.coe_zero, mulTrig_coe, zero_mul, EReal.coe_zero, roundVal_zero]
    · rw [mulTrigPrecRound_eq, toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero n).mp h2).1, mulTrig_coe,
        show fval .one = 1 from fval_of_toVal_coe toVal_one', div_one]
    · refine polarSpecial_eq (by simpa using h2) ?_ p mode
      rw [mulTrigPrecRound_eq, show fval .one = 1 from fval_of_toVal_coe toVal_one', div_one, one_mul]

section

variable (κ : AngleUnit) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`r cos θ + (r sin θ) i`** is the rounding of `CSpec.fromPolar`, for all operands. -/
theorem fromPolarFormUnitPrecRound_eq (r θ : AzBigExpFloat) :
    fromPolarFormUnitPrecRound κ r θ pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.fromPolar r.toVal (CSpec.angle κ θ.toVal)) := by
  unfold fromPolarFormUnitPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), fromPolarPart_eq, fromPolarPart_eq]
  rfl

theorem fromPolar_coe (a x : ℝ) : CSpec.fromPolar (some ((a : ℝ) : EReal)) (some x)
    = CVal.ofComplex (a * Complex.exp (x * Complex.I)) := by
  unfold CSpec.fromPolar CVal.ofComplex
  simp only [mulTrig_coe, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **`r e^(iθ)` is correctly rounded.** -/
theorem fromPolarFormPrecRound_eq_roundC {r θ : AzBigExpFloat} (hr : r.isFinite = true)
    (hθ : θ.isFinite = true) : fromPolarFormPrecRound r θ pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (fval r * Complex.exp (fval θ * Complex.I)) := by
  rw [fromPolarFormPrecRound, fromPolarFormUnitPrecRound_eq, toVal_of_isFinite hr, toVal_of_isFinite hθ,
    roundC, ← fromPolar_coe]
  simp [CSpec.angle, CSpec.toRadians]

/-- **`r e^(2πiθ/u)` is correctly rounded** for a period `u ≠ 0`. -/
theorem fromPolarFormWithPeriodPrecRound_eq_roundC {r θ : AzBigExpFloat} {u : UInt64}
    (hr : r.isFinite = true) (hθ : θ.isFinite = true) (hu : u ≠ 0) :
    fromPolarFormWithPeriodPrecRound r θ u pRe pIm mRe mIm = roundC pRe pIm mRe mIm
      (fval r * Complex.exp ((2 * Real.pi * fval θ / u.toNat : ℝ) * Complex.I)) := by
  rw [fromPolarFormWithPeriodPrecRound, fromPolarFormUnitPrecRound_eq, toVal_of_isFinite hr,
    toVal_of_isFinite hθ, roundC, ← fromPolar_coe]
  simp [CSpec.angle, CSpec.toRadians, hu]

theorem toRat_eq_sign_mul (r : AzRat) : ((AzRat.toRat r : ℚ) : ℝ)
    = (if r.sign then 1 else -1) * ((r.num.toNat : ℝ) / r.den.toNat) := by
  rw [← Rat.num_div_den (AzRat.toRat r)]
  show ((((if r.sign then (r.num.toNat : ℤ) else -(r.num.toNat : ℤ) : ℤ) : ℚ) / (r.den.toNat : ℚ) : ℚ) : ℝ)
    = _
  cases r.sign <;> push_cast <;> simp [neg_div]

theorem fval_ofSignAzNat_div (r : AzRat) (s : Bool) :
    fval (ofSignAzNat (r.sign == s) r.num) / fval (ofAzNat r.den)
      = (if s then 1 else -1) * ((AzRat.toRat r : ℚ) : ℝ) := by
  rw [fval_of_toVal_coe (toVal_ofSignAzNat _ _), fval_of_toVal_coe (toVal_ofAzNat _), toRat_eq_sign_mul]
  cases r.sign <;> cases s <;> simp [neg_div]

/-- **A part of `r cos θ + (r sin θ) i` for rationals is correctly rounded.** -/
theorem fromPolarPartRat_eq (sn : Bool) (r θ : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    fromPolarPartRat κ sn r θ p mode
      = roundVal p mode (polarPartSpec sn (some ((((AzRat.toRat r : ℚ) : ℝ) : ℝ) : EReal))
          (CSpec.angle κ (some ((((AzRat.toRat θ : ℚ) : ℝ) : ℝ) : EReal)))) := by
  unfold fromPolarPartRat
  by_cases hr : r.num = 0
  · have h0 : ((AzRat.toRat r : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff r).mpr hr
    rw [dite_eq_left hr, h0]
    cases CSpec.angle κ (some ((((AzRat.toRat θ : ℚ) : ℝ) : ℝ) : EReal)) with
    | some x => rw [polarPartSpec_some, mulTrig_coe, zero_mul, EReal.coe_zero, roundVal_zero]
    | none =>
      have h : polarPartSpec sn (some ((0 : ℝ) : EReal)) none = some 0 := by
        cases sn <;> simp [polarPartSpec, CSpec.fromPolar]
      rw [h, roundVal_zero]
  have hr0 : ((AzRat.toRat r : ℚ) : ℝ) ≠ 0 := fun h => hr ((AzRat.toRat_eq_zero_iff r).mp h)
  rw [dite_eq_right hr]
  by_cases hu : κ.den = 0
  · have h : CSpec.angle κ (some ((((AzRat.toRat θ : ℚ) : ℝ) : ℝ) : EReal)) = none := by
      unfold CSpec.angle
      rw [Option.bind_some, ite_eq_left (Or.inr (Or.inr ((den_eq_zero_iff κ).mp hu)))]
    have h' : polarPartSpec sn (some ((((AzRat.toRat r : ℚ) : ℝ) : ℝ) : EReal)) none = none := by
      cases sn <;> simp only [polarPartSpec, CSpec.fromPolar, Option.some.injEq, EReal.coe_eq_zero, hr0,
        EReal.coe_ne_top, EReal.coe_ne_bot, or_self, ↓reduceIte, Bool.false_eq_true]
    rw [dite_eq_left hu, h, h', roundVal_none]
  rw [dite_eq_right hu]
  have hκ : κ ≠ some 0 := fun h => hu ((den_eq_zero_iff κ).mpr h)
  have hang : CSpec.angle κ (some ((((AzRat.toRat θ : ℚ) : ℝ) : ℝ) : EReal))
      = some (CSpec.toRadians κ ((AzRat.toRat θ : ℚ) : ℝ)) := by
    unfold CSpec.angle
    rw [Option.bind_some, ite_eq_right (by simp [hκ]), EReal.toReal_coe]
  rw [hang, polarPartSpec_some, ← trigFn_unit, mulTrig_coe]
  by_cases hθ : θ.num = 0
  · have h0 : ((AzRat.toRat θ : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff θ).mpr hθ
    rw [dite_eq_left hθ, h0, zero_div]
    have h1 : trigFn κ.isSome sn 0 = if sn then 0 else 1 := by
      cases κ.isSome <;> cases sn <;> simp [trigFn]
    rw [h1]
    cases sn with
    | true => simp only [↓reduceIte, mul_zero, EReal.coe_zero, roundVal_zero]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact ofAzRatRound_eq_roundVal r p mode
  · rw [dite_eq_right hθ, mulTrigPrecRound_eq, fval_ofSignAzNat_div]
    have ha : ((AzRat.toRat θ : ℚ) : ℝ) / κ.den.toNat = (if θ.sign then 1 else -1)
        * angleVal θ.num (AzInt.ofInt 0) (θ.den * κ.den) := by
      rw [toRat_eq_sign_mul, angleVal, AzNat.toNat_mul, AzInt.toInt_ofInt, zpow_zero, mul_one,
        mul_div_assoc, div_div]
      push_cast; rfl
    rw [ha]
    congr 3
    cases θ.sign with
    | true => simp
    | false =>
      rw [ite_eq_right Bool.false_ne_true, neg_one_mul, trigFn_neg]
      cases sn <;> simp

/-- **`r cos θ + (r sin θ) i` for rationals** is the rounding of `CSpec.fromPolar`. -/
theorem fromPolarFormUnitRatPrecRound_eq (r θ : AzRat) :
    fromPolarFormUnitRatPrecRound κ r θ pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.fromPolar (some ((((AzRat.toRat r : ℚ) : ℝ) : ℝ) : EReal))
          (CSpec.angle κ (some ((((AzRat.toRat θ : ℚ) : ℝ) : ℝ) : EReal)))) := by
  unfold fromPolarFormUnitRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), fromPolarPartRat_eq,
    fromPolarPartRat_eq]
  rfl

/-- **`r e^(iθ)` is correctly rounded** for rationals. -/
theorem fromPolarFormRatPrecRound_eq_roundC (r θ : AzRat) :
    fromPolarFormRatPrecRound r θ pRe pIm mRe mIm = roundC pRe pIm mRe mIm
      (((AzRat.toRat r : ℚ) : ℝ) * Complex.exp (((AzRat.toRat θ : ℚ) : ℝ) * Complex.I)) := by
  rw [fromPolarFormRatPrecRound, fromPolarFormUnitRatPrecRound_eq, roundC, ← fromPolar_coe]
  simp [CSpec.angle, CSpec.toRadians]

end

end Azurite.AzComplexBigExpFloat
