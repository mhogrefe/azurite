/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Elementary
public import Azurite.AzFloat.Equiv.Arith
public import Azurite.AzBigExpFloat.Equiv.Cbrt
public import Azurite.AzBigExpFloat.Equiv.CbrtRat
public import Azurite.AzBigExpFloat.Equiv.Exp
public import Azurite.AzBigExpFloat.Equiv.ExpM1
public import Azurite.AzBigExpFloat.Equiv.ExpM1Rat
public import Azurite.AzBigExpFloat.Equiv.ExpRat
public import Azurite.AzBigExpFloat.Equiv.Ln
public import Azurite.AzBigExpFloat.Equiv.LnP1
public import Azurite.AzBigExpFloat.Equiv.LnRat
public import Azurite.AzBigExpFloat.Equiv.Log10
public import Azurite.AzBigExpFloat.Equiv.Log2
public import Azurite.AzBigExpFloat.Equiv.Log2P1
public import Azurite.AzBigExpFloat.Equiv.Log2Rat
public import Azurite.AzBigExpFloat.Equiv.LogBase
public import Azurite.AzBigExpFloat.Equiv.LogBaseFloat
public import Azurite.AzBigExpFloat.Equiv.LogBaseFloatP1
public import Azurite.AzBigExpFloat.Equiv.LogBaseP1
public import Azurite.AzBigExpFloat.Equiv.LogBasePow2
public import Azurite.AzBigExpFloat.Equiv.LogBasePow2P1
public import Azurite.AzBigExpFloat.Equiv.LogBasePow2Rat
public import Azurite.AzBigExpFloat.Equiv.LogBaseRat
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatBase
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatBaseP1
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatFloat
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatRat
public import Azurite.AzBigExpFloat.Equiv.Pow
public import Azurite.AzBigExpFloat.Equiv.Pow10
public import Azurite.AzBigExpFloat.Equiv.Pow2
public import Azurite.AzBigExpFloat.Equiv.Pow2M1
public import Azurite.AzBigExpFloat.Equiv.Pow2M1Rat
public import Azurite.AzBigExpFloat.Equiv.Pow2Rat
public import Azurite.AzBigExpFloat.Equiv.PowBase
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1Rat
public import Azurite.AzBigExpFloat.Equiv.PowBaseRat
public import Azurite.AzBigExpFloat.Equiv.PowInt
public import Azurite.AzBigExpFloat.Equiv.PowRat
public import Azurite.AzBigExpFloat.Equiv.Recip
public import Azurite.AzBigExpFloat.Equiv.Rsqrt

@[expose] public section

/-!
# Correctness of the exponentials, logarithms and powers on `AzFloat`

Each function is `fitRange` of its correctly rounded `AzBigExpFloat` value (`roundVal` of the
exact value, by the `AzBigExpFloat` theorems), so `toVal_fitRange_finite` and
`tag_fitRange_roundVal` give its value and `Ordering`; the last argument of `fitRange` is the
sign of an exact zero result. `1/x` and `x^y` at `−0` reduce to `+0` by negation.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem expPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    expPrecRound x p mode
      = fitRange (liftVal Spec.exp x.big p mode) p mode true := by
  rw [expPrecRound, AzBigExpFloat.expPrecRound_eq_liftVal]

theorem expRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    expRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.exp ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [expRatPrecRound, AzBigExpFloat.expRatPrecRound_eq]

theorem expM1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    expM1PrecRound x p mode
      = fitRange (liftVal Spec.expM1 x.big p mode) p mode (!x.negZero) := by
  rw [expM1PrecRound, AzBigExpFloat.expM1PrecRound_eq_liftVal]

theorem expM1RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    expM1RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.expM1 ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [expM1RatPrecRound, AzBigExpFloat.expM1RatPrecRound_eq]

theorem lnPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnPrecRound x p mode
      = fitRange (liftVal Spec.log x.big p mode) p mode true := by
  rw [lnPrecRound, AzBigExpFloat.lnPrecRound_eq_liftVal]

theorem lnRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.log ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [lnRatPrecRound, AzBigExpFloat.lnRatPrecRound_eq]

theorem lnP1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnP1PrecRound x p mode
      = fitRange (liftVal (fun a => Spec.log (a + 1)) x.big p mode) p mode (!x.negZero) := by
  rw [lnP1PrecRound, AzBigExpFloat.lnP1PrecRound_eq_liftVal]

theorem log2PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log2PrecRound x p mode
      = fitRange (liftVal Spec.log2 x.big p mode) p mode true := by
  rw [log2PrecRound, AzBigExpFloat.log2PrecRound_eq_liftVal]

theorem log2RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log2RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.log2 ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [log2RatPrecRound, AzBigExpFloat.log2RatPrecRound_eq]

theorem log2P1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log2P1PrecRound x p mode
      = fitRange (liftVal (fun a => Spec.log2 (a + 1)) x.big p mode) p mode (!x.negZero) := by
  rw [log2P1PrecRound, AzBigExpFloat.log2P1PrecRound_eq_liftVal]

theorem log10PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log10PrecRound x p mode
      = fitRange (liftVal Spec.log10 x.big p mode) p mode true := by
  rw [log10PrecRound, AzBigExpFloat.log10PrecRound_eq_liftVal]

theorem log10RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log10RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.log10 ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [log10RatPrecRound, AzBigExpFloat.log10RatPrecRound_eq]

theorem log10P1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log10P1PrecRound x p mode
      = fitRange (liftVal (fun a => Spec.log10 (a + 1)) x.big p mode) p mode (!x.negZero) := by
  rw [log10P1PrecRound, AzBigExpFloat.log10P1PrecRound_eq_liftVal]

theorem logBasePrecRound_eq (x : AzFloat) (b : UInt64) (hb : 2 ≤ b.toNat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBasePrecRound x b p mode
      = fitRange (liftVal (Spec.logBase b.toNat) x.big p mode) p mode true := by
  rw [logBasePrecRound, AzBigExpFloat.logBasePrecRound_eq_liftVal (hb := hb)]

theorem logBaseRatPrecRound_eq (q : AzRat) (b : UInt64) (hb : 2 ≤ b.toNat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBaseRatPrecRound q b p mode
      = fitRange (roundVal p mode (Spec.logBase b.toNat ((AzRat.toRat q : ℝ) : EReal)))
          p mode true := by
  rw [logBaseRatPrecRound, AzBigExpFloat.logBaseRatPrecRound_eq (hb := hb)]

theorem logBaseP1PrecRound_eq (x : AzFloat) (b : UInt64) (hb : 2 ≤ b.toNat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBaseP1PrecRound x b p mode
      = fitRange (liftVal (fun a => Spec.logBase b.toNat (a + 1)) x.big p mode)
          p mode (!x.negZero) := by
  rw [logBaseP1PrecRound, AzBigExpFloat.logBaseP1PrecRound_eq_liftVal (hb := hb)]

theorem logBaseFloatPrecRound_eq (x b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    logBaseFloatPrecRound x b p mode
      = fitRange (liftVal₂ Spec.logBaseFloat x.big b.big p mode) p mode
          (logZeroSign (AzBigExpFloat.le AzBigExpFloat.one x.big)
            (AzBigExpFloat.lt AzBigExpFloat.one b.big)) := by
  rw [logBaseFloatPrecRound, AzBigExpFloat.logBaseFloatLimPrecRound_eq_liftVal₂]

theorem logBaseFloatP1PrecRound_eq (x b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    logBaseFloatP1PrecRound x b p mode
      = fitRange (liftVal₂ (fun a bv => Spec.logBaseFloat (a + 1) bv) x.big b.big p mode)
          p mode (logZeroSign x.signBit (AzBigExpFloat.lt AzBigExpFloat.one b.big)) := by
  rw [logBaseFloatP1PrecRound, AzBigExpFloat.logBaseFloatP1LimPrecRound_eq_liftVal₂]

theorem logBasePow2PrecRound_eq (x : AzFloat) (k : AzInt) (hk : k ≠ 0) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBasePow2PrecRound x k p mode
      = fitRange (liftVal (Spec.logBasePow2 k.toInt) x.big p mode) p mode true := by
  rw [logBasePow2PrecRound, AzBigExpFloat.logBasePow2PrecRound_eq_liftVal (hk := hk)]

theorem logBasePow2P1PrecRound_eq (x : AzFloat) (k : AzInt) (hk : k ≠ 0) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBasePow2P1PrecRound x k p mode
      = fitRange (liftVal (fun a => Spec.logBasePow2 k.toInt (a + 1)) x.big p mode)
          p mode ((!x.negZero) == k.sign) := by
  rw [logBasePow2P1PrecRound, AzBigExpFloat.logBasePow2P1PrecRound_eq_liftVal (hk := hk)]

theorem logBasePow2RatPrecRound_eq (q : AzRat) (k : AzInt) (hk : k ≠ 0) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBasePow2RatPrecRound q k p mode
      = fitRange (roundVal p mode (Spec.logBasePow2 k.toInt ((AzRat.toRat q : ℝ) : EReal)))
          p mode true := by
  rw [logBasePow2RatPrecRound, AzBigExpFloat.logBasePow2RatPrecRound_eq (hk := hk)]

theorem logBaseRatBasePrecRound_eq (x : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBaseRatBasePrecRound x b p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.logBaseFloat a ((AzRat.toRat b :
          ℝ) : EReal))) p mode true := by
  rw [logBaseRatBasePrecRound, AzBigExpFloat.logBaseRatBaseLimPrecRound_eq]

theorem logBaseRatBaseP1PrecRound_eq (x : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBaseRatBaseP1PrecRound x b p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.logBaseFloat (a + 1)
          ((AzRat.toRat b : ℝ) : EReal))) p mode (!x.negZero) := by
  rw [logBaseRatBaseP1PrecRound, AzBigExpFloat.logBaseRatBaseP1LimPrecRound_eq]

theorem logBaseRatFloatPrecRound_eq (q : AzRat) (b : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBaseRatFloatPrecRound q b p mode
      = fitRange (roundVal p mode (b.big.toVal.bind fun bv => Spec.logBaseFloat ((AzRat.toRat q :
          ℝ) : EReal) bv)) p mode
          (logZeroSign (decide (1 ≤ q)) (AzBigExpFloat.lt AzBigExpFloat.one b.big)) := by
  rw [logBaseRatFloatPrecRound, AzBigExpFloat.logBaseRatFloatLimPrecRound_eq]

theorem logBaseRatRatPrecRound_eq (q b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    logBaseRatRatPrecRound q b p mode
      = fitRange (roundVal p mode (Spec.logBaseFloat ((AzRat.toRat q : ℝ) : EReal)
          ((AzRat.toRat b : ℝ) : EReal))) p mode true := by
  rw [logBaseRatRatPrecRound, AzBigExpFloat.logBaseRatRatLimPrecRound_eq]

theorem pow10PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10PrecRound x p mode
      = fitRange (liftVal (Spec.powBase 10) x.big p mode) p mode true := by
  rw [pow10PrecRound, AzBigExpFloat.pow10PrecRound_eq_liftVal]

theorem pow10RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.powBase 10 ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [pow10RatPrecRound, AzBigExpFloat.pow10RatPrecRound_eq]

theorem pow10M1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10M1PrecRound x p mode
      = fitRange (liftVal (Spec.powBaseM1 10) x.big p mode) p mode (!x.negZero) := by
  rw [pow10M1PrecRound, AzBigExpFloat.pow10M1PrecRound_eq_liftVal]

theorem pow10M1RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow10M1RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.powBaseM1 10 ((AzRat.toRat q : ℝ) : EReal)))
          p mode true := by
  rw [pow10M1RatPrecRound, AzBigExpFloat.pow10M1RatPrecRound_eq]

theorem pow2PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow2PrecRound x p mode
      = fitRange (liftVal Spec.pow2 x.big p mode) p mode true := by
  rw [pow2PrecRound, AzBigExpFloat.pow2PrecRound_eq_liftVal]

theorem pow2RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow2RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.pow2 ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [pow2RatPrecRound, AzBigExpFloat.pow2RatPrecRound_eq]

theorem pow2M1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow2M1PrecRound x p mode
      = fitRange (liftVal Spec.pow2M1 x.big p mode) p mode (!x.negZero) := by
  rw [pow2M1PrecRound, AzBigExpFloat.pow2M1PrecRound_eq_liftVal]

theorem pow2M1RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    pow2M1RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.pow2M1 ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [pow2M1RatPrecRound, AzBigExpFloat.pow2M1RatPrecRound_eq]

theorem powBasePrecRound_eq (u : UInt64) (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powBasePrecRound u x p mode
      = fitRange (roundVal p mode (Spec.powBaseOpt u.toNat x.big.toVal)) p mode true := by
  rw [powBasePrecRound, AzBigExpFloat.powBaseLimPrecRound_eq]

theorem powBaseRatPrecRound_eq (u : UInt64) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powBaseRatPrecRound u q p mode
      = fitRange (roundVal p mode (Spec.powBase u.toNat ((AzRat.toRat q : ℝ) : EReal)))
          p mode true := by
  rw [powBaseRatPrecRound, AzBigExpFloat.powBaseRatLimPrecRound_eq]

theorem powBaseM1PrecRound_eq (u : UInt64) (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powBaseM1PrecRound u x p mode
      = fitRange (roundVal p mode (Spec.powBaseM1Opt u.toNat x.big.toVal)) p mode (!x.negZero) := by
  rw [powBaseM1PrecRound, AzBigExpFloat.powBaseM1LimPrecRound_eq]

theorem powBaseM1RatPrecRound_eq (u : UInt64) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powBaseM1RatPrecRound u q p mode
      = fitRange (roundVal p mode (Spec.powBaseM1 u.toNat ((AzRat.toRat q : ℝ) : EReal)))
          p mode true := by
  rw [powBaseM1RatPrecRound, AzBigExpFloat.powBaseM1RatLimPrecRound_eq]

theorem cbrtPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cbrtPrecRound x p mode
      = fitRange (liftVal Spec.cbrt x.big p mode) p mode (!x.negZero) := by
  rw [cbrtPrecRound, AzBigExpFloat.cbrtPrecRound_eq_liftVal]

theorem cbrtRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cbrtRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.cbrt ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [cbrtRatPrecRound, AzBigExpFloat.cbrtRatPrecRound_eq]

theorem rsqrtPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    rsqrtPrecRound x p mode
      = fitRange (liftVal Spec.rsqrt x.big p mode) p mode true := by
  rw [rsqrtPrecRound, AzBigExpFloat.rsqrtPrecRound_eq_liftVal]

theorem recipPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.isZero = false) : recipPrecRound x p mode
      = fitRange (liftVal (fun a => Spec.div 1 a) x.big p mode) p mode x.signBit := by
  rw [recipPrecRound, hx, ← AzBigExpFloat.recipPrecRound_eq_liftVal]
  rfl

/-- `1/(±0) = ±∞`. -/
theorem recipPrecRound_of_isZero (x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.isZero = true) : recipPrecRound x p mode = (infinity x.signBit, .eq) := by
  rw [recipPrecRound, hx]
  rfl

theorem powPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : (x.negZero && AzBigExpFloat.isOddInteger y.big) = false) : powPrecRound x y p mode
      = fitRange (roundVal p mode (Spec.pow x.big.toVal y.big.toVal)) p mode
          (!(x.signBit == false && AzBigExpFloat.isOddInteger y.big)) := by
  unfold powPrecRound
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.powLimPrecRound_eq]

/-- `(−0)^y` for an odd integer `y` is the negation of `(+0)^y`. -/
theorem powPrecRound_of_negZero (x y : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) (hy : AzBigExpFloat.isOddInteger y.big = true) :
    powPrecRound x y p mode
      = (-(powPrecRound posZero y p mode).1, (powPrecRound posZero y p mode).2.swap) := by
  unfold powPrecRound
  simp [hx, hy, posZero, signBit, signBit?]

theorem powRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : (x.negZero && ratIsOddInteger q) = false) : powRatPrecRound x q p mode
      = fitRange (roundVal p mode (Spec.pow x.big.toVal (some ((AzRat.toRat q : ℝ) : EReal))))
          p mode (!(x.signBit == false && ratIsOddInteger q)) := by
  unfold powRatPrecRound
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.powRatLimPrecRound_eq]

theorem powRatPrecRound_of_negZero (x : AzFloat) (q : AzRat) (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) (hq : ratIsOddInteger q = true) :
    powRatPrecRound x q p mode
      = (-(powRatPrecRound posZero q p mode).1, (powRatPrecRound posZero q p mode).2.swap) := by
  unfold powRatPrecRound
  simp [hx, hq, posZero, signBit, signBit?]

theorem powIntPrecRound_eq (x : AzFloat) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hnan : (x.isNaN && n == 0) = false)
    (h : (x.negZero && n.abs.isOdd) = false) : powIntPrecRound x n p mode
      = fitRange (liftVal (Spec.powInt n.toInt) x.big p mode) p mode
          (!(x.signBit == false && n.abs.isOdd)) := by
  unfold powIntPrecRound
  simp only [hnan, h, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.powIntLimPrecRound_eq_liftVal]

/-- `NaN⁰ = 1`. -/
theorem powIntPrecRound_of_nan (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.isNaN = true) :
    powIntPrecRound x 0 p mode = fitRange (roundVal p mode (some 1)) p mode true := by
  unfold powIntPrecRound
  rw [ite_eq_left (by simp [hx]), AzBigExpFloat.powIntPrecRound_eq]
  have : x.big.toVal = none := by
    unfold isNaN at hx; cases hb : x.big <;> simp_all [AzBigExpFloat.isNaN, AzBigExpFloat.toVal]
  rw [this]
  rfl

theorem powIntPrecRound_of_negZero (x : AzFloat) (n : AzInt) (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) (hn : n.abs.isOdd = true) :
    powIntPrecRound x n p mode
      = (-(powIntPrecRound posZero n p mode).1, (powIntPrecRound posZero n p mode).2.swap) := by
  have hnan : x.isNaN = false := by
    have := x.negZero_zero hx
    simp [isNaN, this, AzBigExpFloat.isNaN]
  unfold powIntPrecRound
  rw [ite_eq_right (by simp [hnan])]
  simp [hx, hn, posZero, signBit, signBit?, isNaN, AzBigExpFloat.isNaN]

theorem powIntExactPrecRound_eq (x : AzFloat) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) (h : (x.negZero && n.abs.isOdd) = false) :
    powIntExactPrecRound x n p mode
      = fitRange (liftVal (Spec.powInt n.toInt) x.big p mode) p mode
          (!(x.signBit == false && n.abs.isOdd)) := by
  unfold powIntExactPrecRound
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.powIntExactPrecRound_eq_liftVal]

theorem powIntExactPrecRound_of_negZero (x : AzFloat) (n : AzInt) (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) (hn : n.abs.isOdd = true) :
    powIntExactPrecRound x n p mode
      = (-(powIntExactPrecRound posZero n p mode).1,
          (powIntExactPrecRound posZero n p mode).2.swap) := by
  unfold powIntExactPrecRound
  simp [hx, hn, posZero, signBit, signBit?]

end Azurite.AzFloat
