/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.DigitConstants
public import Azurite.AzFloat.Misc
public import Azurite.AzFloat.Equiv.Trig
public import Azurite.AzBigExpFloat.Equiv.AddMul
public import Azurite.AzBigExpFloat.Equiv.AddMulRat
public import Azurite.AzBigExpFloat.Equiv.AddSubRat
public import Azurite.AzBigExpFloat.Equiv.Atan2
public import Azurite.AzBigExpFloat.Equiv.Catalan
public import Azurite.AzBigExpFloat.Equiv.Constants
public import Azurite.AzBigExpFloat.Equiv.DivRat
public import Azurite.AzBigExpFloat.Equiv.Dottie
public import Azurite.AzBigExpFloat.Equiv.EulerGamma
public import Azurite.AzBigExpFloat.Equiv.ExpConstants
public import Azurite.AzBigExpFloat.Equiv.GammaConstants
public import Azurite.AzBigExpFloat.Equiv.GaussConstant
public import Azurite.AzBigExpFloat.Equiv.Gelfond
public import Azurite.AzBigExpFloat.Equiv.GelfondSchneider
public import Azurite.AzBigExpFloat.Equiv.GlaisherKinkelin
public import Azurite.AzBigExpFloat.Equiv.Lemniscate
public import Azurite.AzBigExpFloat.Equiv.Ln2
public import Azurite.AzBigExpFloat.Equiv.MulAddMul
public import Azurite.AzBigExpFloat.Equiv.MulAddMulRat
public import Azurite.AzBigExpFloat.Equiv.MulRat
public import Azurite.AzBigExpFloat.Equiv.OmegaConstant
public import Azurite.AzBigExpFloat.Equiv.Phi
public import Azurite.AzBigExpFloat.Equiv.Pi
public import Azurite.AzBigExpFloat.Equiv.PiConstants
public import Azurite.AzBigExpFloat.Equiv.Precision
public import Azurite.AzBigExpFloat.Equiv.PrimeConstant
public import Azurite.AzBigExpFloat.Equiv.Product
public import Azurite.AzBigExpFloat.Equiv.ProuhetThueMorse
public import Azurite.AzBigExpFloat.Equiv.Ramanujan
public import Azurite.AzBigExpFloat.Equiv.RatPow
public import Azurite.AzBigExpFloat.Equiv.RatPowRat
public import Azurite.AzBigExpFloat.Equiv.Rem
public import Azurite.AzBigExpFloat.Equiv.RoundToInteger
public import Azurite.AzBigExpFloat.Equiv.SqrtRat
public import Azurite.AzBigExpFloat.Equiv.Sum

@[expose] public section

/-!
# Correctness of the constants and the remaining arithmetic on `AzFloat`

Each function is `fitRange` of its correctly rounded `AzBigExpFloat` value (for `γ` and the
Glaisher–Kinkelin constant, or `NaN` when the fuel bound is reached), so `toVal_fitRange_finite`
and `tag_fitRange_roundVal` give its value and `Ordering`; the last argument of `fitRange` is the
sign of an exact zero.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem eulerGammaPrecRound_eq_or (p : ℕ) [NeZero p] (mode : RoundingMode) :
    eulerGammaPrecRound p mode
        = fitRange (liftVal₀ (some ((Real.eulerMascheroniConstant : ℝ) : EReal)) p mode) p mode
            true ∨
      eulerGammaPrecRound p mode = (nan, .eq) := by
  rcases AzBigExpFloat.eulerGammaPrecRound_eq_or p mode with h | h
  · exact Or.inl (by rw [eulerGammaPrecRound, h])
  · exact Or.inr (by rw [eulerGammaPrecRound, h]; rfl)

theorem glaisherKinkelinPrecRound_eq_or (p : ℕ) [NeZero p] (mode : RoundingMode) :
    glaisherKinkelinPrecRound p mode
        = fitRange (roundVal p mode (some ((DLMF.glaisherA : ℝ) : EReal))) p mode true ∨
      glaisherKinkelinPrecRound p mode = (nan, .eq) := by
  rcases AzBigExpFloat.glaisherKinkelinPrecRound_eq_or p mode with h | h
  · exact Or.inl (by rw [glaisherKinkelinPrecRound, h])
  · exact Or.inr (by rw [glaisherKinkelinPrecRound, h]; rfl)

theorem setPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    setPrecRound x p mode = fitRange (liftE id x.big p mode) p mode x.signBit := by
  rw [setPrecRound, AzBigExpFloat.setPrecRound_eq_liftE]

theorem roundToIntegerThenPrecRound_eq (x : AzFloat) (irm : RoundingMode) (p : ℕ) [NeZero p]
    (rm : RoundingMode) : roundToIntegerThenPrecRound x irm p rm
      = fitRange (liftE (Spec.rint irm) x.big p rm) p rm x.signBit := by
  rw [roundToIntegerThenPrecRound, AzBigExpFloat.roundToIntegerThenPrecRound_eq_liftE]

/-- Rounding to an integer is the `AzBigExpFloat` rounding (`roundToIntegerPrecRound_spec`: the
value rounded into the integers of precision `p`), fitted into range. -/
theorem roundToIntegerPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    roundToIntegerPrecRound x p mode
      = ((fitRange ((AzBigExpFloat.roundToIntegerPrecRound x.big p mode).1,
            (AzBigExpFloat.roundToIntegerPrecRound x.big p mode).2.1) p mode x.signBit).1,
          (fitRange ((AzBigExpFloat.roundToIntegerPrecRound x.big p mode).1,
            (AzBigExpFloat.roundToIntegerPrecRound x.big p mode).2.1) p mode x.signBit).2,
          (AzBigExpFloat.roundToIntegerPrecRound x.big p mode).2.2) := rfl

theorem sumPrecRound_eq (xs : List AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sumPrecRound xs p mode
      = fitRange (roundVal p mode (Spec.sum (xs.map (·.big)))) p mode (sumZeroSign xs mode) := by
  rw [sumPrecRound, AzBigExpFloat.sumPrecRound_eq]

theorem productPrecRound_eq (xs : List AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    productPrecRound xs p mode
      = fitRange (roundVal p mode (Spec.product (xs.map (·.big)))) p mode
          (productZeroSign xs) := by
  rw [productPrecRound, AzBigExpFloat.productPrecRound_eq]

theorem catalanConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    catalanConstantPrecRound p mode
      = fitRange (liftVal₀ (some ((Azurite.catalanConstant : ℝ) : EReal)) p mode) p mode true := by
  rw [catalanConstantPrecRound, AzBigExpFloat.catalanConstantPrecRound_eq_liftVal₀]

theorem cbrt2PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cbrt2PrecRound p mode
      = fitRange (liftVal₀ (some ((realCbrt 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [cbrt2PrecRound, AzBigExpFloat.cbrt2PrecRound_eq_liftVal₀]

theorem champernowneConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    champernowneConstantPrecRound p mode
      = fitRange (roundVal p mode (some ((champernowneReal 10 : ℝ) : EReal))) p mode true := by
  rw [champernowneConstantPrecRound, AzBigExpFloat.champernowneConstantPrecRound_eq]

theorem champernowneConstantBasePrecRound_eq {b : UInt64} (hb : 2 ≤ b.toNat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : champernowneConstantBasePrecRound b p mode
      = fitRange (roundVal p mode (some ((champernowneReal b.toNat : ℝ) : EReal))) p mode true := by
  rw [champernowneConstantBasePrecRound, AzBigExpFloat.champernowneConstantBasePrecRound_eq p mode hb]

theorem copelandErdosConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    copelandErdosConstantPrecRound p mode
      = fitRange (roundVal p mode (some ((copelandErdosReal 10 : ℝ) : EReal))) p mode true := by
  rw [copelandErdosConstantPrecRound, AzBigExpFloat.copelandErdosConstantPrecRound_eq]

theorem copelandErdosConstantBasePrecRound_eq {b : UInt64} (hb : 2 ≤ b.toNat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : copelandErdosConstantBasePrecRound b p mode
      = fitRange (roundVal p mode (some ((copelandErdosReal b.toNat : ℝ) : EReal))) p mode true := by
  rw [copelandErdosConstantBasePrecRound, AzBigExpFloat.copelandErdosConstantBasePrecRound_eq p mode hb]

theorem dottiePrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    dottiePrecRound p mode
      = fitRange (liftVal₀ (some ((Azurite.dottieNumber : ℝ) : EReal)) p mode) p mode true := by
  rw [dottiePrecRound, AzBigExpFloat.dottiePrecRound_eq_liftVal₀]

theorem ePrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ePrecRound p mode
      = fitRange (liftVal₀ (some ((Real.exp 1 : ℝ) : EReal)) p mode) p mode true := by
  rw [ePrecRound, AzBigExpFloat.ePrecRound_eq_liftVal₀]

theorem gammaOneQuarterPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaOneQuarterPrecRound p mode
      = fitRange (roundVal p mode (some ((Real.Gamma (1 / 4) : ℝ) : EReal))) p mode true := by
  rw [gammaOneQuarterPrecRound, AzBigExpFloat.gammaOneQuarterPrecRound_eq]

theorem gammaOneThirdPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaOneThirdPrecRound p mode
      = fitRange (roundVal p mode (some ((Real.Gamma (1 / 3) : ℝ) : EReal))) p mode true := by
  rw [gammaOneThirdPrecRound, AzBigExpFloat.gammaOneThirdPrecRound_eq]

theorem gaussConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gaussConstantPrecRound p mode
      = fitRange (liftVal₀ (some (((BZ.AGM 1 (Real.sqrt 2))⁻¹ : ℝ) : EReal)) p mode) p mode
          true := by
  rw [gaussConstantPrecRound, AzBigExpFloat.gaussConstantPrecRound_eq_liftVal₀]

theorem gelfondPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gelfondPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.exp Real.pi : ℝ) : EReal)) p mode) p mode true := by
  rw [gelfondPrecRound, AzBigExpFloat.gelfondPrecRound_eq_liftVal₀]

theorem gelfondSchneiderPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gelfondSchneiderPrecRound p mode
      = fitRange (liftVal₀ (some (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [gelfondSchneiderPrecRound, AzBigExpFloat.gelfondSchneiderPrecRound_eq_liftVal₀]

theorem lemniscateConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lemniscateConstantPrecRound p mode
      = fitRange (liftVal₀ (some ((BZ.lemniscate : ℝ) : EReal)) p mode) p mode true := by
  rw [lemniscateConstantPrecRound, AzBigExpFloat.lemniscateConstantPrecRound_eq_liftVal₀]

theorem liouvilleConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    liouvilleConstantPrecRound p mode
      = fitRange (roundVal p mode (some ((liouvilleReal 10 : ℝ) : EReal))) p mode true := by
  rw [liouvilleConstantPrecRound, AzBigExpFloat.liouvilleConstantPrecRound_eq]

theorem liouvilleConstantBasePrecRound_eq {b : UInt64} (hb : 2 ≤ b.toNat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : liouvilleConstantBasePrecRound b p mode
      = fitRange (roundVal p mode (some ((liouvilleReal b.toNat : ℝ) : EReal))) p mode true := by
  rw [liouvilleConstantBasePrecRound, AzBigExpFloat.liouvilleConstantBasePrecRound_eq p mode hb]

theorem ln10PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ln10PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.log 10 : ℝ) : EReal)) p mode) p mode true := by
  rw [ln10PrecRound, AzBigExpFloat.ln10PrecRound_eq_liftVal₀]

theorem ln2PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ln2PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.log 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [ln2PrecRound, AzBigExpFloat.ln2PrecRound_eq_liftVal₀]

theorem log10EPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log10EPrecRound p mode
      = fitRange (liftVal₀ (some (((Real.log 10)⁻¹ : ℝ) : EReal)) p mode) p mode true := by
  rw [log10EPrecRound, AzBigExpFloat.log10EPrecRound_eq_liftVal₀]

theorem log10TwoPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log10TwoPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.log 2 / Real.log 10 : ℝ) : EReal)) p mode) p mode true := by
  rw [log10TwoPrecRound, AzBigExpFloat.log10TwoPrecRound_eq_liftVal₀]

theorem log2EPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log2EPrecRound p mode
      = fitRange (liftVal₀ (some (((Real.log 2)⁻¹ : ℝ) : EReal)) p mode) p mode true := by
  rw [log2EPrecRound, AzBigExpFloat.log2EPrecRound_eq_liftVal₀]

theorem log2TenPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    log2TenPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.log 10 / Real.log 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [log2TenPrecRound, AzBigExpFloat.log2TenPrecRound_eq_liftVal₀]

theorem omegaConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    omegaConstantPrecRound p mode
      = fitRange (roundVal p mode (some ((DLMF.lambertW0 1 : ℝ) : EReal))) p mode true := by
  rw [omegaConstantPrecRound, AzBigExpFloat.omegaConstantPrecRound_eq]

theorem oneDivPiPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    oneDivPiPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi⁻¹ : ℝ) : EReal)) p mode) p mode true := by
  rw [oneDivPiPrecRound, AzBigExpFloat.oneDivPiPrecRound_eq_liftVal₀]

theorem oneDivSqrtPiPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    oneDivSqrtPiPrecRound p mode
      = fitRange (liftVal₀ (some (((Real.sqrt Real.pi)⁻¹ : ℝ) : EReal)) p mode) p mode true := by
  rw [oneDivSqrtPiPrecRound, AzBigExpFloat.oneDivSqrtPiPrecRound_eq_liftVal₀]

theorem oneDivSqrtTauPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    oneDivSqrtTauPrecRound p mode
      = fitRange (liftVal₀ (some (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : EReal)) p mode)
          p mode true := by
  rw [oneDivSqrtTauPrecRound, AzBigExpFloat.oneDivSqrtTauPrecRound_eq_liftVal₀]

theorem phiPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    phiPrecRound p mode
      = fitRange (liftVal₀ (some (((1 + Real.sqrt 5) / 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [phiPrecRound, AzBigExpFloat.phiPrecRound_eq_liftVal₀]

theorem piDiv2PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piDiv2PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi / 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [piDiv2PrecRound, AzBigExpFloat.piDiv2PrecRound_eq_liftVal₀]

theorem piDiv3PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piDiv3PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi / 3 : ℝ) : EReal)) p mode) p mode true := by
  rw [piDiv3PrecRound, AzBigExpFloat.piDiv3PrecRound_eq_liftVal₀]

theorem piDiv4PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piDiv4PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi / 4 : ℝ) : EReal)) p mode) p mode true := by
  rw [piDiv4PrecRound, AzBigExpFloat.piDiv4PrecRound_eq_liftVal₀]

theorem piDiv6PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piDiv6PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi / 6 : ℝ) : EReal)) p mode) p mode true := by
  rw [piDiv6PrecRound, AzBigExpFloat.piDiv6PrecRound_eq_liftVal₀]

theorem piDiv8PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piDiv8PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi / 8 : ℝ) : EReal)) p mode) p mode true := by
  rw [piDiv8PrecRound, AzBigExpFloat.piDiv8PrecRound_eq_liftVal₀]

theorem piPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.pi : ℝ) : EReal)) p mode) p mode true := by
  rw [piPrecRound, AzBigExpFloat.piPrecRound_eq_liftVal₀]

theorem piThreeQuartersPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    piThreeQuartersPrecRound p mode
      = fitRange (liftVal₀ (some ((3 * Real.pi / 4 : ℝ) : EReal)) p mode) p mode true := by
  rw [piThreeQuartersPrecRound, AzBigExpFloat.piThreeQuartersPrecRound_eq_liftVal₀]

theorem primeConstantPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    primeConstantPrecRound p mode
      = fitRange (liftVal₀ (some ((primeConstantReal : ℝ) : EReal)) p mode) p mode true := by
  rw [primeConstantPrecRound, AzBigExpFloat.primeConstantPrecRound_eq_liftVal₀]

theorem prouhetThueMorsePrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    prouhetThueMorsePrecRound p mode
      = fitRange (liftVal₀ (some ((prouhetThueMorseConstant : ℝ) : EReal)) p mode) p mode true := by
  rw [prouhetThueMorsePrecRound, AzBigExpFloat.prouhetThueMorsePrecRound_eq_liftVal₀]

theorem ramanujanPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ramanujanPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.exp (Real.pi * Real.sqrt 163) : ℝ) : EReal)) p mode)
          p mode true := by
  rw [ramanujanPrecRound, AzBigExpFloat.ramanujanPrecRound_eq_liftVal₀]

theorem sqrt2Over2PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrt2Over2PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt 2 / 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrt2Over2PrecRound, AzBigExpFloat.sqrt2Over2PrecRound_eq_liftVal₀]

theorem sqrt2PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrt2PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt 2 : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrt2PrecRound, AzBigExpFloat.sqrt2PrecRound_eq_liftVal₀]

theorem sqrt3Over3PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrt3Over3PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt 3 / 3 : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrt3Over3PrecRound, AzBigExpFloat.sqrt3Over3PrecRound_eq_liftVal₀]

theorem sqrt3PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrt3PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt 3 : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrt3PrecRound, AzBigExpFloat.sqrt3PrecRound_eq_liftVal₀]

theorem sqrt5Over5PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrt5Over5PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt 5 / 5 : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrt5Over5PrecRound, AzBigExpFloat.sqrt5Over5PrecRound_eq_liftVal₀]

theorem sqrt5PrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrt5PrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt 5 : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrt5PrecRound, AzBigExpFloat.sqrt5PrecRound_eq_liftVal₀]

theorem sqrtPiPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrtPiPrecRound p mode
      = fitRange (liftVal₀ (some ((Real.sqrt Real.pi : ℝ) : EReal)) p mode) p mode true := by
  rw [sqrtPiPrecRound, AzBigExpFloat.sqrtPiPrecRound_eq_liftVal₀]

theorem tauPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tauPrecRound p mode
      = fitRange (liftVal₀ (some ((2 * Real.pi : ℝ) : EReal)) p mode) p mode true := by
  rw [tauPrecRound, AzBigExpFloat.tauPrecRound_eq_liftVal₀]

theorem twoDivPiPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    twoDivPiPrecRound p mode
      = fitRange (liftVal₀ (some ((2 / Real.pi : ℝ) : EReal)) p mode) p mode true := by
  rw [twoDivPiPrecRound, AzBigExpFloat.twoDivPiPrecRound_eq_liftVal₀]

theorem twoDivSqrtPiPrecRound_eq (p : ℕ) [NeZero p] (mode : RoundingMode) :
    twoDivSqrtPiPrecRound p mode
      = fitRange (liftVal₀ (some ((2 / Real.sqrt Real.pi : ℝ) : EReal)) p mode) p mode true := by
  rw [twoDivSqrtPiPrecRound, AzBigExpFloat.twoDivSqrtPiPrecRound_eq_liftVal₀]

theorem addMulPrecRound_eq (x y z : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    addMulPrecRound x y z p mode
      = fitRange (liftVal₃ Spec.addMul x.big y.big z.big p mode)
          p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.isZero) (y.signBit == z.signBit)
          mode) := by
  rw [addMulPrecRound, AzBigExpFloat.addMulPrecRound_eq_liftVal₃]

theorem addMulRatPrecRound_eq (x y : AzFloat) (z : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    addMulRatPrecRound x y z p mode
      = fitRange (liftVal₂ (fun a b => Spec.addMul a b ((AzRat.toRat z : ℝ) : EReal))
          x.big y.big p mode) p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.num == 0)
          (y.signBit == z.sign) mode) := by
  rw [addMulRatPrecRound, AzBigExpFloat.addMulRatPrecRound_eq_liftVal₂]

theorem addRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    addRatPrecRound x q p mode
      = fitRange (liftVal (fun a => Spec.add a ((AzRat.toRat q : ℝ) : EReal)) x.big p mode)
          p mode (if x.isZero && q.num == 0 then x.signBit else mode != .Floor) := by
  rw [addRatPrecRound, AzBigExpFloat.addRatPrecRound_eq_liftVal]

theorem divRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hq : (q.num == 0) = false) :
    divRatPrecRound x q p mode
      = fitRange (liftVal (fun a => Spec.div a ((AzRat.toRat q : ℝ) : EReal)) x.big p mode)
          p mode (x.signBit == q.sign) := by
  simp only [divRatPrecRound, hq, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.divRatPrecRound_eq_liftVal]

/-- Division by the rational `0` (Malachite's `Float`, following MPFR): `NaN` for a `NaN` or
zero `x`, otherwise the infinity with the sign of `x` (`±∞ / 0 = ±∞`). -/
theorem divRatPrecRound_of_zero (x : AzFloat) (q : AzRat) (p : ℕ) (mode : RoundingMode)
    (hq : (q.num == 0) = true) :
    divRatPrecRound x q p mode
      = if x.isNaN || x.isZero then (nan, .eq) else (infinity x.signBit, .eq) := by
  simp only [divRatPrecRound, hq, ↓reduceIte]

theorem mulAddMulRatPrecRound_eq (x y z : AzFloat) (w : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    mulAddMulRatPrecRound x y z w p mode
      = fitRange (liftVal₃ (fun a b c => Spec.mulAddMul a b c ((AzRat.toRat w : ℝ) : EReal))
          x.big y.big z.big p mode) p mode (fusedZeroSign (x.isZero || y.isZero)
          (x.signBit == y.signBit) (z.isZero || w.num == 0) (z.signBit == w.sign) mode) := by
  rw [mulAddMulRatPrecRound, AzBigExpFloat.mulAddMulRatPrecRound_eq_liftVal₃]

theorem mulRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    mulRatPrecRound x q p mode
      = fitRange (liftVal (fun a => Spec.mul a ((AzRat.toRat q : ℝ) : EReal)) x.big p mode)
          p mode (x.signBit == q.sign) := by
  rw [mulRatPrecRound, AzBigExpFloat.mulRatPrecRound_eq_liftVal]

theorem mulSubMulRatPrecRound_eq (x y z : AzFloat) (w : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    mulSubMulRatPrecRound x y z w p mode
      = fitRange (liftVal₃ (fun a b c => Spec.mulSubMul a b c ((AzRat.toRat w : ℝ) : EReal))
          x.big y.big z.big p mode) p mode (fusedZeroSign (x.isZero || y.isZero)
          (x.signBit == y.signBit) (z.isZero || w.num == 0) (z.signBit != w.sign) mode) := by
  rw [mulSubMulRatPrecRound, AzBigExpFloat.mulSubMulRatPrecRound_eq_liftVal₃]

theorem ratDivPrecRound_eq (q : AzRat) (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.isZero = false) :
    ratDivPrecRound q x p mode
      = fitRange (liftVal (fun a => Spec.div ((AzRat.toRat q : ℝ) : EReal) a) x.big p mode)
          p mode (q.sign == x.signBit) := by
  simp only [ratDivPrecRound, hx, Bool.false_eq_true, ↓reduceIte]
  rw [AzBigExpFloat.ratDivPrecRound_eq_liftVal]

/-- `q / (±0)`: `NaN` for `q = 0`, otherwise the infinity with the exclusive-or of the signs. -/
theorem ratDivPrecRound_of_isZero (q : AzRat) (x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.isZero = true) :
    ratDivPrecRound q x p mode
      = if q.num == 0 then (nan, .eq) else (infinity (q.sign == x.signBit), .eq) := by
  simp only [ratDivPrecRound, hx, ↓reduceIte]

theorem ratPowPrecRound_eq (q : AzRat) (y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ratPowPrecRound q y p mode
      = fitRange (roundVal p mode (Spec.pow (some ((AzRat.toRat q : ℝ) : EReal)) y.big.toVal))
          p mode true := by
  rw [ratPowPrecRound, AzBigExpFloat.ratPowLimPrecRound_eq]

theorem ratPowRatPrecRound_eq (q r : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ratPowRatPrecRound q r p mode
      = fitRange (roundVal p mode (Spec.pow (some ((AzRat.toRat q : ℝ) : EReal))
          (some ((AzRat.toRat r : ℝ) : EReal)))) p mode true := by
  rw [ratPowRatPrecRound, AzBigExpFloat.ratPowRatLimPrecRound_eq]

theorem ratSubPrecRound_eq (q : AzRat) (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ratSubPrecRound q x p mode
      = fitRange (liftVal (fun a => Spec.sub ((AzRat.toRat q : ℝ) : EReal) a) x.big p mode)
          p mode (if x.isZero && q.num == 0 then !x.signBit else mode != .Floor) := by
  rw [ratSubPrecRound, AzBigExpFloat.ratSubPrecRound_eq_liftVal]

theorem remPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    remPrecRound x y p mode
      = fitRange (liftVal₂ Spec.rem x.big y.big p mode) p mode x.signBit := by
  rw [remPrecRound, AzBigExpFloat.remPrecRound_eq_liftVal₂]

theorem rsqrtRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    rsqrtRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.rsqrt ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [rsqrtRatPrecRound, AzBigExpFloat.rsqrtRatPrecRound_eq]

theorem sqrtRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrtRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.sqrt ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [sqrtRatPrecRound, AzBigExpFloat.sqrtRatPrecRound_eq]

theorem subMulPrecRound_eq (x y z : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    subMulPrecRound x y z p mode
      = fitRange (liftVal₃ Spec.subMul x.big y.big z.big p mode)
          p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.isZero) (y.signBit != z.signBit)
          mode) := by
  rw [subMulPrecRound, AzBigExpFloat.subMulPrecRound_eq_liftVal₃]

theorem subMulRatPrecRound_eq (x y : AzFloat) (z : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    subMulRatPrecRound x y z p mode
      = fitRange (liftVal₂ (fun a b => Spec.subMul a b ((AzRat.toRat z : ℝ) : EReal))
          x.big y.big p mode) p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.num == 0)
          (y.signBit != z.sign) mode) := by
  rw [subMulRatPrecRound, AzBigExpFloat.subMulRatPrecRound_eq_liftVal₂]

theorem subRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    subRatPrecRound x q p mode
      = fitRange (liftVal (fun a => Spec.sub a ((AzRat.toRat q : ℝ) : EReal)) x.big p mode)
          p mode (if x.isZero && q.num == 0 then x.signBit else mode != .Floor) := by
  rw [subRatPrecRound, AzBigExpFloat.subRatPrecRound_eq_liftVal]

theorem mulAddMulPrecRound_eq (x y z w : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    mulAddMulPrecRound x y z w p mode
      = fitRange (liftVal₄ Spec.mulAddMul x.big y.big z.big w.big p mode)
          p mode (fusedZeroSign (x.isZero || y.isZero) (x.signBit == y.signBit)
          (z.isZero || w.isZero) (z.signBit == w.signBit) mode) := by
  rw [mulAddMulPrecRound, AzBigExpFloat.mulAddMulPrecRound_eq_liftVal₄]

theorem mulSubMulPrecRound_eq (x y z w : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    mulSubMulPrecRound x y z w p mode
      = fitRange (liftVal₄ Spec.mulSubMul x.big y.big z.big w.big p mode)
          p mode (fusedZeroSign (x.isZero || y.isZero) (x.signBit == y.signBit)
          (z.isZero || w.isZero) (z.signBit != w.signBit) mode) := by
  rw [mulSubMulPrecRound, AzBigExpFloat.mulSubMulPrecRound_eq_liftVal₄]

end Azurite.AzFloat
