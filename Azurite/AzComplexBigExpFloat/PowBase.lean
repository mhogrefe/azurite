/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Equiv.Compound
public import Azurite.AzComplexBigExpFloat.Equiv.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.PowBaseM1Parts

@[expose] public section

/-!
# `u^z` and `u^z − 1` for a natural base `u`

For a 64-bit natural number `u` and the principal power `u^z = e^(z ln u)`:

* `powBasePrecRound u z`, `pow2PrecRound z` and `pow10PrecRound z` are `u^z`, `2^z` and `10^z`: the functions `gaussianRatPowPrecRound` of
  `GaussianRatPow.lean` at the integer `u`;
* `powBaseM1PrecRound u z`, `pow2M1PrecRound z` and `pow10M1PrecRound z` are `u^z − 1`, `2^z − 1` and `10^z − 1`, where the real part is not computed from
  a rounded `u^z`, so that it is accurate for a small `z` (`PowBaseM1Parts.lean`);

and with `GaussianRat` the same for a Gaussian rational `z`.  The parts are rounded independently, each once and without fuel.

**Special values.**  `u^z` has those of the complex power, with the rule for `e^w` at `w = z ln u`: `u^(−∞ + bi) = 0`, and `u^(∞ + bi)` is infinite with the
signs of `cos (b ln u)` and `sin (b ln u)`; also `1^z = 1` for every `z`, `0^0 = 1`, `0^z = 0` for `Re z > 0`, and `0^z = NaN + NaN i` otherwise.  Those of
`u^z − 1` are obtained by subtracting `1`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- A natural number as a Gaussian rational. -/
def baseRat (u : UInt64) : AzGaussianRat := .ofParts u.toAzNat.toAzInt.toAzRat 0

theorem toComplex_baseRat (u : UInt64) : (baseRat u).toComplex = ((u.toNat : ℝ) : ℂ) := by
  unfold baseRat
  rw [toComplex_intExponent, AzNat.toInt_toAzInt, UInt64.toNat_toAzNat]
  push_cast; rfl

theorem baseRat_ne_zero {u : UInt64} (hu : 2 ≤ u.toNat) : (baseRat u).toComplex ≠ 0 := by
  rw [toComplex_baseRat]
  exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast (by omega : u.toNat ≠ 0))

/-! ### `u^z` -/

/-- **`u^z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def powBasePrecRound (u : UInt64) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gaussianRatPowPrecRound (baseRat u) z pRe pIm mRe mIm

/-- **`u^w`** for a Gaussian rational `w`. -/
def powBaseGaussianRatPrecRound (u : UInt64) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gaussianRatPowGaussianRatPrecRound (baseRat u) w pRe pIm mRe mIm

/-! ### The functions for the real part of `u^z − 1` -/

section

variable {u : UInt64} (hu : 2 ≤ u.toNat)

include hu

theorem log_base_pos : 0 < Real.log u.toNat := Real.log_pos (by exact_mod_cast (by omega : 1 < u.toNat))

/-- The parts of `u^(a + bi)`. -/
theorem partOf_base (sn : Bool) (a b : ℝ) : partOf sn ((baseRat u).toComplex ^ (⟨a, b⟩ : ℂ))
    = (u.toNat : ℝ) ^ a * if sn then Real.sin (Real.log u.toNat * b) else Real.cos (Real.log u.toNat * b) := by
  have h0 : (0 : ℝ) < u.toNat := by exact_mod_cast (by omega : 0 < u.toNat)
  rw [partOf_cpow_parts sn (baseRat_ne_zero hu), toComplex_baseRat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, Complex.arg_ofReal_of_nonneg h0.le,
    zero_mul, sub_zero, zero_mul, add_zero, Real.rpow_def_of_pos h0]
  rfl

theorem irrational_base (a : ℚ) {b : ℚ} (hb : b ≠ 0) (sn : Bool) :
    Irrational ((u.toNat : ℝ) ^ (a : ℝ) * if sn then Real.sin (Real.log u.toNat * b) else Real.cos (Real.log u.toNat * b)) := by
  rw [← partOf_base hu, toComplex_baseRat]
  have e : ((u.toNat : ℝ) : ℂ) = ⟨((u.toNat : ℚ) : ℝ), ((0 : ℚ) : ℝ)⟩ := by apply Complex.ext <;> simp
  rw [e]
  refine irrational_cpow_part sn (c := a) (d := b) ?_ ?_ hb
  · rw [← e]; exact Complex.ofReal_ne_zero.mpr (by exact_mod_cast (by omega : u.toNat ≠ 0))
  · have : 2 * 2 ≤ u.toNat * u.toNat := Nat.mul_le_mul hu hu
    rw [mul_zero, add_zero]
    exact_mod_cast (by omega : u.toNat * u.toNat ≠ 1)

theorem cos_abs_mul (b : ℝ) : Real.cos (|b| * Real.log u.toNat) = Real.cos (Real.log u.toNat * b) := by
  rw [← Real.cos_abs (Real.log u.toNat * b), abs_mul, abs_of_pos (log_base_pos hu), mul_comm]

theorem rpow_low {a : ℝ} {K : ℕ} (h : a ≤ -(K : ℝ)) : (u.toNat : ℝ) ^ a ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  have h2 : (2 : ℝ) ≤ u.toNat := by exact_mod_cast hu
  calc (u.toNat : ℝ) ^ a ≤ (u.toNat : ℝ) ^ (-(K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) h
    _ ≤ (2 : ℝ) ^ (-(K : ℝ)) := Real.rpow_le_rpow_of_nonpos two_pos h2 (by simp)
    _ = _ := by rw [← Real.rpow_intCast]; push_cast; rfl

/-- `ln u`, correctly rounded. -/
theorem rounds_lnBase : Rounds (LogBaseKind.nat u).ln (Real.log u.toNat) := fun p _ mode => LogBaseKind.ln_eq p mode (decide_eq_true hu)

end

/-- A function that gives `NaN` at precision `0`. -/
def atPrec (f : (p : ℕ) → [NeZero p] → RoundingMode → AzBigExpFloat × Ordering) : Roundable := fun p mode =>
  if h : p = 0 then (.nan, .eq) else haveI : NeZero p := ⟨h⟩; f p mode

theorem atPrec_eq (f : (p : ℕ) → [NeZero p] → RoundingMode → AzBigExpFloat × Ordering) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    atPrec f p mode = f p mode := by
  unfold atPrec
  rw [dite_eq_right (NeZero.ne p)]

theorem isFinite_zero' : (AzBigExpFloat.zero).isFinite = true := rfl

/-- The functions for floats `a` and `b`. -/
def powM1Float (u : UInt64) (hu : 2 ≤ u.toNat) (a b : AzBigExpFloat) (ha : a.isFinite = true) (hb : b.isFinite = true) : PowM1Fns where
  re := atPrec fun p _ mode => ratPowFloatPart false (baseRat u) (baseRat_ne_zero hu) a b ha hb p mode
  m1 := AzBigExpFloat.powBaseM1LimPrecRound u a
  pow := AzBigExpFloat.powBasePrecRound u a
  arg := linEncl b.abs .zero .one (rndEncl (LogBaseKind.nat u).ln) (fun _ => ptEncl .zero)
  low := fun K => le a (-.ofAzNat (AzNat.ofNat K))
  neg := (ratPowFloatPart false (baseRat u) (baseRat_ne_zero hu) .zero b isFinite_zero' hb 2 .Nearest).1.isNegative

theorem powM1Float_valid {u : UInt64} (hu : 2 ≤ u.toNat) {a b : AzBigExpFloat} (ha : a.isFinite = true) (hb : b.isNormal = true) :
    (powM1Float u hu a b ha ((isNormal_iff_isFinite_ne_zero b).mp hb).1).Valid ((u.toNat : ℝ) ^ fval a) (|fval b| * Real.log u.toNat) := by
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have h0 : (0 : ℝ) < u.toNat := by exact_mod_cast (by omega : 0 < u.toNat)
  have hav := toVal_of_isFinite ha
  have hc := cos_abs_mul hu (fval b)
  refine ⟨by positivity, mul_nonneg (abs_nonneg _) (log_base_pos hu).le, fun p _ mode => ?_, fun p _ mode => ?_, fun p _ mode => ?_, ?_, fun K hK => ?_, ?_, ?_⟩
  · show atPrec _ p mode = _
    rw [atPrec_eq, ratPowFloatPart_eq, partOf_base hu, hc]; rfl
  · show AzBigExpFloat.powBaseM1LimPrecRound u a p mode = _
    rw [powBaseM1LimPrecRound_eq, hav, Spec.powBaseM1Opt_some, Spec.powBaseM1_coe, ite_eq_right (fun h => by omega)]
  · show AzBigExpFloat.powBasePrecRound u a p mode = _
    rw [powBasePrecRound_eq, hav]
    unfold Spec.nanIf
    rw [ite_eq_right (fun h => by omega), Spec.powBaseOpt_some, Spec.powBase_coe, ite_eq_right (fun h => by omega)]
  · have := ECv.lin (toVal_abs_of_isFinite hbf) toVal_zero_real toVal_one' one_pos (rndEncl_eCv (rounds_lnBase hu)) (ECv.exact toVal_zero_real)
    rw [mul_zero, add_zero, div_one] at this
    exact this
  · have := (le_eq_true_iff hav (toVal_neg_of_coe (toVal_ofAzNat _))).mp hK
    rw [AzNat.toNat_ofNat] at this
    exact rpow_low hu this
  · show (ratPowFloatPart false (baseRat u) (baseRat_ne_zero hu) .zero b isFinite_zero' hbf 2 .Nearest).1.isNegative = true ↔ _
    rw [ratPowFloatPart_eq, isNegative_two, partOf_base hu, hc, show fval .zero = 0 from rfl, Real.rpow_zero, one_mul]
    rfl
  · obtain ⟨q, hq⟩ := exists_rat_fval ha
    obtain ⟨r, hr⟩ := exists_rat_fval hbf
    have hr0 : r ≠ 0 := by rintro rfl; exact fval_normal_ne_zero hb (by rw [hr, Rat.cast_zero])
    have := irrational_base hu q hr0 false
    rw [hc, hq, hr]
    exact this

/-- The functions for rational numbers `a` and `b`. -/
def powM1Rat (u : UInt64) (hu : 2 ≤ u.toNat) (a b : AzRat) : PowM1Fns where
  re := atPrec fun p _ mode => powRatPart false (baseRat u) (.ofParts a b) (baseRat_ne_zero hu) p mode
  m1 := AzBigExpFloat.powBaseM1RatLimPrecRound u a
  pow := AzBigExpFloat.powBaseRatPrecRound u a
  arg := linEncl (.ofAzNat b.num) .zero (.ofAzNat b.den) (rndEncl (LogBaseKind.nat u).ln) (fun _ => ptEncl .zero)
  low := fun K => decide (a ≤ (-(AzNat.ofNat K).toAzInt).toAzRat)
  neg := (powRatPart false (baseRat u) (.ofParts 0 b) (baseRat_ne_zero hu) 2 .Nearest).1.isNegative

theorem powM1Rat_valid {u : UInt64} (hu : 2 ≤ u.toNat) {a b : AzRat} (hb : b.num ≠ 0) :
    (powM1Rat u hu a b).Valid ((u.toNat : ℝ) ^ (AzRat.toRat a : ℝ)) (|(AzRat.toRat b : ℝ)| * Real.log u.toNat) := by
  have h0 : (0 : ℝ) < u.toNat := by exact_mod_cast (by omega : 0 < u.toNat)
  have hc := cos_abs_mul hu (AzRat.toRat b : ℝ)
  have hd : (0 : ℝ) < b.den.toNat := by exact_mod_cast AzRat.den_toNat_pos b
  have hab : |(AzRat.toRat b : ℝ)| = (b.num.toNat : ℝ) / b.den.toNat := by
    rw [AzRat.toRat_cast_eq, abs_div, abs_of_pos hd]
    split_ifs <;> simp
  refine ⟨by positivity, mul_nonneg (abs_nonneg _) (log_base_pos hu).le, fun p _ mode => ?_, fun p _ mode => ?_, fun p _ mode => ?_, ?_, fun K hK => ?_, ?_, ?_⟩
  · show atPrec _ p mode = _
    rw [atPrec_eq, powRatPart_eq, AzGaussianRat.toComplex_ofParts]
    have := partOf_base hu false (AzRat.toRat a : ℝ) (AzRat.toRat b : ℝ)
    rw [hc]
    exact congrArg (fun x : ℝ => roundVal p mode (some (x : EReal))) this
  · show AzBigExpFloat.powBaseM1RatLimPrecRound u a p mode = _
    rw [powBaseM1RatLimPrecRound_eq, Spec.powBaseM1_coe, ite_eq_right (fun h => by omega)]
  · show AzBigExpFloat.powBaseRatPrecRound u a p mode = _
    rw [powBaseRatPrecRound_eq]
    unfold Spec.nanIf
    rw [ite_eq_right (fun h => by omega), Spec.powBase_coe, ite_eq_right (fun h => by omega)]
  · have := ECv.lin (toVal_ofAzNat b.num) toVal_zero_real (toVal_ofAzNat b.den) hd (rndEncl_eCv (rounds_lnBase hu)) (ECv.exact toVal_zero_real)
    rw [mul_zero, add_zero, mul_div_right_comm, ← hab] at this
    exact this
  · have h1 := (AzRat.le_iff_toRat_le _ _).mp (of_decide_eq_true hK)
    rw [AzRat.toRat_toAzRat_int, AzInt.toInt_neg, AzNat.toInt_toAzInt, AzNat.toNat_ofNat] at h1
    refine rpow_low hu ?_
    exact_mod_cast h1
  · show (powRatPart false (baseRat u) (.ofParts 0 b) (baseRat_ne_zero hu) 2 .Nearest).1.isNegative = true ↔ _
    rw [powRatPart_eq, isNegative_two, AzGaussianRat.toComplex_ofParts, partOf_base hu, hc, AzRat.toRat_zero, Rat.cast_zero, Real.rpow_zero, one_mul]
    rfl
  · rw [hc]
    exact irrational_base hu (AzRat.toRat a) (toRat_ne_zero hb) false

/-! ### `u^z − 1` -/

/-- An exact number minus `1`. -/
def exactM1 (x : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering := AzBigExpFloat.subPrecRound x .one p mode

/-- The real part of `u^z − 1`. -/
def powBaseM1Re (u : UInt64) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h : 2 ≤ u.toNat ∧ z.re.isFinite = true ∧ z.im.isNormal = true then
    powM1Round (powM1Float u h.1 z.re z.im h.2.1 ((isNormal_iff_isFinite_ne_zero _).mp h.2.2).1) ⟨_, _, powM1Float_valid h.1 h.2.1 h.2.2⟩ p mode
  else if 2 ≤ u.toNat ∧ z.re.isFinite = true ∧ z.im.isZero = true then AzBigExpFloat.powBaseM1LimPrecRound u z.re p mode
  -- the real part of `u^z` is `0`, `1`, infinite or `NaN`
  else exactM1 (powBasePrecRound u z 2 2 .Nearest .Nearest).1.re p mode

/-- **`u^z − 1`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def powBaseM1PrecRound (u : UInt64) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    let r := powBasePrecRound u z 2 pIm .Nearest mIm
    pair (powBaseM1Re u z pRe mRe) (r.1.im, r.2.2)

/-- The real part of `u^w − 1` for a Gaussian rational `w`. -/
def powBaseM1RatRe (u : UInt64) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hu : 2 ≤ u.toNat then
    if hb : w.im.num = 0 then AzBigExpFloat.powBaseM1RatLimPrecRound u w.re p mode
    else powM1Round (powM1Rat u hu w.re w.im) ⟨_, _, powM1Rat_valid hu hb⟩ p mode
  else exactM1 (powBaseGaussianRatPrecRound u w 2 2 .Nearest .Nearest).1.re p mode

/-- **`u^w − 1`** for a Gaussian rational `w`. -/
def powBaseM1GaussianRatPrecRound (u : UInt64) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    let r := powBaseGaussianRatPrecRound u w 2 pIm .Nearest mIm
    pair (powBaseM1RatRe u w pRe mRe) (r.1.im, r.2.2)

/-! ### The bases `2` and `10` -/

/-- `2^z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def pow2PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBasePrecRound 2 z pRe pIm mRe mIm

/-- `10^z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def pow10PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBasePrecRound 10 z pRe pIm mRe mIm

/-- `2^z − 1`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def pow2M1PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseM1PrecRound 2 z pRe pIm mRe mIm

/-- `10^z − 1`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def pow10M1PrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseM1PrecRound 10 z pRe pIm mRe mIm

/-- `2^w` for a Gaussian rational `w`. -/
def pow2GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseGaussianRatPrecRound 2 w pRe pIm mRe mIm

/-- `10^w` for a Gaussian rational `w`. -/
def pow10GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := powBaseGaussianRatPrecRound 10 w pRe pIm mRe mIm

/-- `2^w − 1` for a Gaussian rational `w`. -/
def pow2M1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  powBaseM1GaussianRatPrecRound 2 w pRe pIm mRe mIm

/-- `10^w − 1` for a Gaussian rational `w`. -/
def pow10M1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  powBaseM1GaussianRatPrecRound 10 w pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
