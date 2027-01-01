/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Special
public import Azurite.AzFloat.Equiv.Trig
public import Azurite.AzBigExpFloat.Equiv.Agm
public import Azurite.AzBigExpFloat.Equiv.BarnesG
public import Azurite.AzBigExpFloat.Equiv.BarnesGRat
public import Azurite.AzBigExpFloat.Equiv.Beta
public import Azurite.AzBigExpFloat.Equiv.BetaFloatRat
public import Azurite.AzBigExpFloat.Equiv.BetaRat
public import Azurite.AzBigExpFloat.Equiv.Digamma
public import Azurite.AzBigExpFloat.Equiv.DigammaRat
public import Azurite.AzBigExpFloat.Equiv.Factorial
public import Azurite.AzBigExpFloat.Equiv.FallingFactorial
public import Azurite.AzBigExpFloat.Equiv.Gamma
public import Azurite.AzBigExpFloat.Equiv.GammaExtremum
public import Azurite.AzBigExpFloat.Equiv.GammaRat
public import Azurite.AzBigExpFloat.Equiv.GenPochhammer
public import Azurite.AzBigExpFloat.Equiv.GenPochhammerRat
public import Azurite.AzBigExpFloat.Equiv.LambertW
public import Azurite.AzBigExpFloat.Equiv.LnBeta
public import Azurite.AzBigExpFloat.Equiv.LnBetaRat
public import Azurite.AzBigExpFloat.Equiv.LnGamma
public import Azurite.AzBigExpFloat.Equiv.LnGammaRat
public import Azurite.AzBigExpFloat.Equiv.LnQBeta
public import Azurite.AzBigExpFloat.Equiv.LnQGamma
public import Azurite.AzBigExpFloat.Equiv.Pochhammer
public import Azurite.AzBigExpFloat.Equiv.PochhammerRat
public import Azurite.AzBigExpFloat.Equiv.Polygamma
public import Azurite.AzBigExpFloat.Equiv.PolygammaRat
public import Azurite.AzBigExpFloat.Equiv.PsiZero
public import Azurite.AzBigExpFloat.Equiv.QBeta
public import Azurite.AzBigExpFloat.Equiv.QGamma
public import Azurite.AzBigExpFloat.Equiv.TreeT
public import Azurite.AzBigExpFloat.Equiv.WrightOmega

@[expose] public section

/-!
# Correctness of the special functions on `AzFloat`

Each function is `fitRange` of its `AzBigExpFloat` value; where that is correctly rounded or
`NaN` at a fuel bound (`…_eq_or`), so is the `AzFloat` function, and `toVal_fitRange_finite` and
`tag_fitRange_roundVal` give the value and `Ordering`. `Γ`, `ψ` and the even polygammas at `−0`
are the reflection of their value at `+0`. `lnBarnesG` and `lnAbsBarnesG` are specified by the
`ZivSpec` of their `AzBigExpFloat` versions.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

/-! ### Poles at zero arguments -/

theorem fitPole_nil (r : AzBigExpFloat × Ordering) (p : ℕ) (mode : RoundingMode) :
    fitPole [] r p mode = fitRange r p mode true := rfl

/-- At the pole (`+∞` from the right) the result is `±∞` by the common sign of the zero
arguments, and `NaN` for zeros of opposite signs. -/
theorem fitPole_cons_infinity (s : Bool) (rest : List Bool) {r : AzBigExpFloat × Ordering}
    {t : Bool} (hr : r.1 = .infinity t) (p : ℕ) (mode : RoundingMode) :
    fitPole (s :: rest) r p mode
      = if rest.all (· == s) then (infinity s, .eq) else (nan, .eq) := by
  unfold fitPole
  rw [hr]

theorem fitLnPole_eq_or_of {r : AzBigExpFloat × Ordering} {v : AzBigExpFloat × Ordering}
    (zs : List Bool) (p : ℕ) (mode : RoundingMode) (h : r = v ∨ r = (AzBigExpFloat.nan, .eq)) :
    fitLnPole zs r p mode = fitRange v p mode true ∨ fitLnPole zs r p mode = (nan, .eq) := by
  have hfit : fitRange r p mode true = fitRange v p mode true ∨
      fitRange r p mode true = (nan, .eq) := by
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; rfl)
  unfold fitLnPole
  split
  · exact hfit
  · split
    · split
      · exact hfit
      · exact Or.inr rfl
    · exact hfit

theorem zeroSigns_eq_nil (xs : List AzFloat) (h : ∀ x ∈ xs, x.isZero = false) :
    zeroSigns xs = [] := by
  unfold zeroSigns
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx])]
  rfl

theorem ratZeroSigns_eq_nil (qs : List AzRat) (h : ∀ q ∈ qs, q.num ≠ 0) :
    ratZeroSigns qs = [] := by
  unfold ratZeroSigns
  rw [List.filter_eq_nil_iff.mpr (fun q hq => by simp [h q hq])]
  rfl

theorem agmFloatRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmFloatRatPrecRound x q p mode
      = fitRange (roundVal p mode (x.big.toVal.bind fun a => Spec.agm a (AzRat.toRat q : ℝ)))
          p mode true := by
  rw [agmFloatRatPrecRound, AzBigExpFloat.agmFloatRatPrecRound_eq_roundVal]

theorem agmPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmPrecRound x y p mode
      = fitRange (liftVal₂ Spec.agm x.big y.big p mode) p mode true := by
  rw [agmPrecRound, AzBigExpFloat.agmPrecRound_eq_liftVal₂]

theorem agmRatPrecRound_eq (q₁ q₂ : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmRatPrecRound q₁ q₂ p mode
      = fitRange (liftVal₀ (Spec.agm (AzRat.toRat q₁ : ℝ) (AzRat.toRat q₂ : ℝ)) p mode)
          p mode true := by
  rw [agmRatPrecRound, AzBigExpFloat.agmRatPrecRound_eq_liftVal₀]

theorem barnesGPrecRound_eq_or (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    barnesGPrecRound x p mode = fitRange (roundVal p mode (x.big.toVal.bind Spec.barnesG))
        p mode (if x.isZero then x.signBit else true) ∨
      barnesGPrecRound x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.barnesGPrecRound_eq_or x.big p mode with h | h
  · exact Or.inl (by rw [barnesGPrecRound, h])
  · exact Or.inr (by rw [barnesGPrecRound, h]; rfl)

theorem barnesGRatPrecRound_eq_or (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    barnesGRatPrecRound q p mode = fitRange (roundVal p mode (Spec.barnesG ((((AzRat.toRat q : ℚ)
        : ℝ) : ℝ) : EReal))) p mode true ∨
      barnesGRatPrecRound q p mode = (nan, .eq) := by
  rcases AzBigExpFloat.barnesGRatPrecRound_eq_or q p mode with h | h
  · exact Or.inl (by rw [barnesGRatPrecRound, h])
  · exact Or.inr (by rw [barnesGRatPrecRound, h]; rfl)

/-- `B` of a float and a rational is correctly rounded at every argument. -/
theorem betaFloatRatPrecRound_eq (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a] ++ ratZeroSigns [b] = []) :
    betaFloatRatPrecRound a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x =>
        Spec.beta x (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true := by
  rw [betaFloatRatPrecRound, hz, fitPole_nil, AzBigExpFloat.betaFloatRatLimPrecRound_eq]

/-- `B` is correctly rounded at every argument. -/
theorem betaPrecRound_eq (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a, b] = []) :
    betaPrecRound a b p mode = fitRange (liftVal₂ Spec.beta a.big b.big p mode) p mode true := by
  rw [betaPrecRound, hz, fitPole_nil, AzBigExpFloat.betaLimPrecRound_eq]

/-- `B` of two rationals is correctly rounded at every argument. -/
theorem betaRatPrecRound_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaRatPrecRound a b p mode = fitRange (roundVal p mode (Spec.beta (((AzRat.toRat a : ℚ) : ℝ)
        : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true := by
  rw [betaRatPrecRound, AzBigExpFloat.betaRatLimPrecRound_eq]

theorem betaFloatRatPrecRound_eq_or (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a] ++ ratZeroSigns [b] = []) :
    betaFloatRatPrecRound a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x =>
        Spec.beta x (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      betaFloatRatPrecRound a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.betaFloatRatLimPrecRound_eq_or a.big b p mode with h | h
  · exact Or.inl (by rw [betaFloatRatPrecRound, hz, fitPole_nil, h])
  · exact Or.inr (by rw [betaFloatRatPrecRound, hz, fitPole_nil, h]; rfl)

theorem betaPrecRound_eq_or (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a, b] = []) :
    betaPrecRound a b p mode = fitRange (liftVal₂ Spec.beta a.big b.big p mode) p mode true ∨
      betaPrecRound a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.betaLimPrecRound_eq_or a.big b.big p mode with h | h
  · exact Or.inl (by rw [betaPrecRound, hz, fitPole_nil, h])
  · exact Or.inr (by rw [betaPrecRound, hz, fitPole_nil, h]; rfl)

theorem betaRatPrecRound_eq_or (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaRatPrecRound a b p mode = fitRange (roundVal p mode (Spec.beta (((AzRat.toRat a : ℚ) : ℝ)
        : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      betaRatPrecRound a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.betaRatLimPrecRound_eq_or a b p mode with h | h
  · exact Or.inl (by rw [betaRatPrecRound, h])
  · exact Or.inr (by rw [betaRatPrecRound, h]; rfl)

theorem digammaPrecRound_eq_or (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.negZero = false) :
    digammaPrecRound x p mode = fitRange (liftVal Spec.digamma x.big p mode) p mode true ∨
      digammaPrecRound x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.digammaLimPrecRound_eq_or x.big p mode with h | h
  · exact Or.inl (by simp only [digammaPrecRound, hx, Bool.false_eq_true, ↓reduceIte, h])
  · exact Or.inr (by simp only [digammaPrecRound, hx, Bool.false_eq_true, ↓reduceIte, h]; rfl)

/-- At `−0` the result is the reflection of the result at `+0`. -/
theorem digammaPrecRound_of_negZero (x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) :
    digammaPrecRound x p mode = reflectNeg (digammaPrecRound posZero p) mode := by
  rw [digammaPrecRound, hx]
  rfl

theorem digammaRatPrecRound_eq_or (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaRatPrecRound q p mode = fitRange (roundVal p mode (Spec.digamma (((AzRat.toRat q : ℚ)
        : ℝ) : EReal))) p mode true ∨
      digammaRatPrecRound q p mode = (nan, .eq) := by
  rcases AzBigExpFloat.digammaRatLimPrecRound_eq_or q p mode with h | h
  · exact Or.inl (by rw [digammaRatPrecRound, h])
  · exact Or.inr (by rw [digammaRatPrecRound, h]; rfl)

theorem factorialPrecRound_eq_or (n : AzNat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    factorialPrecRound n p mode = fitRange (roundVal p mode (some (((n.toNat.factorial : ℕ) : ℝ)
        : EReal))) p mode true ∨
      factorialPrecRound n p mode = (nan, .eq) := by
  rcases AzBigExpFloat.factorialPrecRound_eq_or n p mode with h | h
  · exact Or.inl (by rw [factorialPrecRound, h])
  · exact Or.inr (by rw [factorialPrecRound, h]; rfl)

theorem fallingFactorialPrecRound_eq (x : AzFloat) (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    fallingFactorialPrecRound x n p mode = fitRange (liftVal (Spec.fallingFactorial n)
        x.big p mode) p mode (if x.isZero then x.signBit == ((n - 1) % 2 == 0) else true) := by
  rw [fallingFactorialPrecRound, AzBigExpFloat.fallingFactorialPrecRound_eq]

theorem fallingFactorialRatPrecRound_eq (q : AzRat) (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    fallingFactorialRatPrecRound q n p mode = fitRange (roundVal p mode (Spec.fallingFactorial n
        (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [fallingFactorialRatPrecRound, AzBigExpFloat.fallingFactorialRatPrecRound_eq]

theorem gammaExtremumPrecRound_eq_or (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaExtremumPrecRound n p mode = fitRange (roundVal p mode (some ((Real.Gamma (psiZeroAt n)
        : ℝ) : EReal))) p mode true ∨
      gammaExtremumPrecRound n p mode = (nan, .eq) := by
  rcases AzBigExpFloat.gammaExtremumPrecRound_eq_or n p mode with h | h
  · exact Or.inl (by rw [gammaExtremumPrecRound, h])
  · exact Or.inr (by rw [gammaExtremumPrecRound, h]; rfl)

theorem gammaPrecRound_eq_or (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.isZero = false) :
    gammaPrecRound x p mode = fitRange (liftVal Spec.gamma x.big p mode) p mode true ∨
      gammaPrecRound x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.gammaPrecRound_eq_or x.big p mode with h | h
  · exact Or.inl (by simp only [gammaPrecRound, hx, Bool.false_eq_true, ↓reduceIte, h])
  · exact Or.inr (by simp only [gammaPrecRound, hx, Bool.false_eq_true, ↓reduceIte, h]; rfl)

/-- `Γ(±0) = ±∞`. -/
theorem gammaPrecRound_of_isZero (x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.isZero = true) : gammaPrecRound x p mode = (infinity x.signBit, .eq) := by
  rw [gammaPrecRound, ite_eq_left hx]

theorem gammaRatPrecRound_eq_or (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hq : q.num ≠ 0) :
    gammaRatPrecRound q p mode = fitRange (roundVal p mode (Spec.gamma (((AzRat.toRat q : ℚ) : ℝ)
        : EReal))) p mode true ∨
      gammaRatPrecRound q p mode = (nan, .eq) := by
  rcases AzBigExpFloat.gammaRatPrecRound_eq_or q p mode with h | h
  · exact Or.inl (by rw [gammaRatPrecRound, ite_eq_right hq, h])
  · exact Or.inr (by rw [gammaRatPrecRound, ite_eq_right hq, h]; rfl)

/-- `Γ(0) = +∞`. -/
theorem gammaRatPrecRound_of_zero (q : AzRat) (p : ℕ) (mode : RoundingMode) (hq : q.num = 0) :
    gammaRatPrecRound q p mode = (posInfinity, .eq) := by
  rw [gammaRatPrecRound, ite_eq_left hq]

theorem genPochhammerPrecRound_eq_or (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerPrecRound x y p mode = fitRange (liftVal₂ Spec.genPochhammer x.big y.big p mode)
        p mode (if x.isZero then x.signBit == AzBigExpFloat.gammaSign y.big else true) ∨
      genPochhammerPrecRound x y p mode = (nan, .eq) := by
  rcases AzBigExpFloat.genPochhammerPrecRound_eq_or x.big y.big p mode with h | h
  · exact Or.inl (by rw [genPochhammerPrecRound, h])
  · exact Or.inr (by rw [genPochhammerPrecRound, h]; rfl)

/-- No fuel where `x`, `y` or `x + y` is an integer. -/
theorem genPochhammerPrecRound_eq_of_int {x y : AzFloat} {xv yv : ℝ}
    (hx : x.big.toVal = some (xv : EReal)) (hy : y.big.toVal = some (yv : EReal))
    (h : (∃ k : ℤ, xv = k) ∨ (∃ k : ℤ, yv = k) ∨ ∃ k : ℤ, xv + yv = k) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochhammerPrecRound x y p mode = fitRange (liftVal₂ Spec.genPochhammer x.big y.big p mode)
        p mode (if x.isZero then x.signBit == AzBigExpFloat.gammaSign y.big else true) := by
  rw [genPochhammerPrecRound, AzBigExpFloat.genPochhammerPrecRound_eq_of_int hx hy h]

theorem genPochhammerRatPrecRound_eq_or (x y : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerRatPrecRound x y p mode = fitRange (roundVal p mode (Spec.genPochhammerReal
        ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ))) p mode true ∨
      genPochhammerRatPrecRound x y p mode = (nan, .eq) := by
  rcases AzBigExpFloat.genPochhammerRatPrecRound_eq_or x y p mode with h | h
  · exact Or.inl (by rw [genPochhammerRatPrecRound, h])
  · exact Or.inr (by rw [genPochhammerRatPrecRound, h]; rfl)

/-- No fuel where `x`, `y` or `x + y` is an integer. -/
theorem genPochhammerRatPrecRound_eq_of_int {x y : AzRat}
    (h : x.den = 1 ∨ y.den = 1 ∨ (x + y).den = 1) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerRatPrecRound x y p mode = fitRange (roundVal p mode (Spec.genPochhammerReal
        ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ))) p mode true := by
  rw [genPochhammerRatPrecRound, AzBigExpFloat.genPochhammerRatPrecRound_eq_of_int h]

theorem lambertW0PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lambertW0PrecRound x p mode
      = fitRange (liftVal Spec.lambertW0 x.big p mode) p mode x.signBit := by
  rw [lambertW0PrecRound, AzBigExpFloat.lambertW0PrecRound_eq]

theorem lambertW0RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lambertW0RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.lambertW0 (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [lambertW0RatPrecRound, AzBigExpFloat.lambertW0RatPrecRound_eq]

theorem lambertWm1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lambertWm1PrecRound x p mode
      = fitRange (liftVal Spec.lambertWm1 x.big p mode) p mode true := by
  rw [lambertWm1PrecRound, AzBigExpFloat.lambertWm1PrecRound_eq]

theorem lambertWm1RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lambertWm1RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.lambertWm1 (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [lambertWm1RatPrecRound, AzBigExpFloat.lambertWm1RatPrecRound_eq]

/-- `lnAbsBarnesGPrecRound` is `AzBigExpFloat.lnAbsBarnesGPrecRound` fitted into range; its
correctness is the `ZivSpec` of `AzBigExpFloat.lnAbsBarnesGPrecRound`. -/
theorem lnAbsBarnesGPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    lnAbsBarnesGPrecRound x p mode
      = (let r := AzBigExpFloat.lnAbsBarnesGPrecRound x.big p mode; (fitRange r.1 p mode true,
          if x.negZero then false else r.2)) := rfl

/-- `lnAbsBarnesGRatPrecRound` is `AzBigExpFloat.lnAbsBarnesGRatPrecRound` fitted into range; its
correctness is the `ZivSpec` of `AzBigExpFloat.lnAbsBarnesGRatPrecRound`. -/
theorem lnAbsBarnesGRatPrecRound_eq (q : AzRat) (p : ℕ) (mode : RoundingMode) :
    lnAbsBarnesGRatPrecRound q p mode
      = (let r := AzBigExpFloat.lnAbsBarnesGRatPrecRound q p mode; (fitRange r.1 p mode true, r.2))
          := rfl

theorem lnAbsBetaFloatRatPrecRound_eq_or (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsBetaFloatRatPrecRound a b p mode).1 = fitRange (roundVal p mode (a.big.toVal.bind fun x
        => Spec.lnAbsBeta x (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      (lnAbsBetaFloatRatPrecRound a b p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a] ++ ratZeroSigns [b]) p mode
    (AzBigExpFloat.lnAbsBetaFloatRatPrecRound_eq_or a.big b p mode)

theorem lnAbsBetaPrecRound_eq_or (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsBetaPrecRound a b p mode).1 = fitRange (liftVal₂ Spec.lnAbsBeta a.big b.big p mode)
        p mode true ∨
      (lnAbsBetaPrecRound a b p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a, b]) p mode
    (AzBigExpFloat.lnAbsBetaPrecRound_eq_or a.big b.big p mode)

theorem lnAbsBetaRatPrecRound_eq_or (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsBetaRatPrecRound a b p mode).1 = fitRange (roundVal p mode (Spec.lnAbsBeta (((AzRat.toRat
        a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      (lnAbsBetaRatPrecRound a b p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsBetaRatPrecRound_eq_or a b p mode with h | h
  · exact Or.inl (by simp only [lnAbsBetaRatPrecRound, h])
  · exact Or.inr (by simp only [lnAbsBetaRatPrecRound, h]; rfl)

theorem lnAbsGammaPrecRound_eq_or (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsGammaPrecRound x p mode).1 = fitRange (liftVal Spec.lnAbsGamma x.big p mode) p mode true ∨
      (lnAbsGammaPrecRound x p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsGammaPrecRound_eq_or x.big p mode with h | h
  · exact Or.inl (by simp only [lnAbsGammaPrecRound, h])
  · exact Or.inr (by simp only [lnAbsGammaPrecRound, h]; rfl)

theorem lnAbsGammaRatPrecRound_eq_or (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsGammaRatPrecRound q p mode).1 = fitRange (roundVal p mode (Spec.lnAbsGamma (((AzRat.toRat
        q : ℚ) : ℝ) : EReal))) p mode true ∨
      (lnAbsGammaRatPrecRound q p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsGammaRatPrecRound_eq_or q p mode with h | h
  · exact Or.inl (by simp only [lnAbsGammaRatPrecRound, h])
  · exact Or.inr (by simp only [lnAbsGammaRatPrecRound, h]; rfl)

theorem lnAbsQBetaFloatFloatRatPrecRound_eq_or (q a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsQBetaFloatFloatRatPrecRound q a b p mode).1 = fitRange (roundVal p mode (q.big.toVal.bind
        fun qe => a.big.toVal.bind fun x => Spec.lnAbsQBeta qe x (((AzRat.toRat b : ℚ) : ℝ)
        : EReal))) p mode true ∨
      (lnAbsQBetaFloatFloatRatPrecRound q a b p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a] ++ ratZeroSigns [b]) p mode
    (AzBigExpFloat.lnAbsQBetaFloatFloatRatPrecRound_eq_or q.big a.big b p mode)

theorem lnAbsQBetaFloatRatRatPrecRound_eq_or (q : AzFloat) (a b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsQBetaFloatRatRatPrecRound q a b p mode).1 = fitRange (roundVal p mode (q.big.toVal.bind
        fun qe => Spec.lnAbsQBeta qe (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ)
        : ℝ) : EReal))) p mode true ∨
      (lnAbsQBetaFloatRatRatPrecRound q a b p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsQBetaFloatRatRatPrecRound_eq_or q.big a b p mode with h | h
  · exact Or.inl (by simp only [lnAbsQBetaFloatRatRatPrecRound, h])
  · exact Or.inr (by simp only [lnAbsQBetaFloatRatRatPrecRound, h]; rfl)

theorem lnAbsQBetaPrecRound_eq_or (q a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsQBetaPrecRound q a b p mode).1 = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        a.big.toVal.bind fun x => b.big.toVal.bind fun y => Spec.lnAbsQBeta qe x y)) p mode true ∨
      (lnAbsQBetaPrecRound q a b p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a, b]) p mode
    (AzBigExpFloat.lnAbsQBetaPrecRound_eq_or q.big a.big b.big p mode)

theorem lnAbsQBetaRatFloatFloatPrecRound_eq_or (q : AzRat) (a b : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsQBetaRatFloatFloatPrecRound q a b p mode).1 = fitRange (roundVal p mode (a.big.toVal.bind
        fun x => b.big.toVal.bind fun y => Spec.lnAbsQBeta (((AzRat.toRat q : ℚ) : ℝ) : EReal)
        x y)) p mode true ∨
      (lnAbsQBetaRatFloatFloatPrecRound q a b p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a, b]) p mode
    (AzBigExpFloat.lnAbsQBetaRatFloatFloatPrecRound_eq_or q a.big b.big p mode)

theorem lnAbsQBetaRatFloatRatPrecRound_eq_or (q : AzRat) (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsQBetaRatFloatRatPrecRound q a b p mode).1 = fitRange (roundVal p mode (a.big.toVal.bind
        fun x => Spec.lnAbsQBeta (((AzRat.toRat q : ℚ) : ℝ) : EReal) x (((AzRat.toRat b : ℚ) : ℝ)
        : EReal))) p mode true ∨
      (lnAbsQBetaRatFloatRatPrecRound q a b p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a] ++ ratZeroSigns [b]) p mode
    (AzBigExpFloat.lnAbsQBetaRatFloatRatPrecRound_eq_or q a.big b p mode)

theorem lnAbsQBetaRatPrecRound_eq_or (q a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsQBetaRatPrecRound q a b p mode).1 = fitRange (roundVal p mode (Spec.lnAbsQBeta
        (((AzRat.toRat q : ℚ) : ℝ) : EReal) (((AzRat.toRat a : ℚ) : ℝ) : EReal)
        (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      (lnAbsQBetaRatPrecRound q a b p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsQBetaRatPrecRound_eq_or q a b p mode with h | h
  · exact Or.inl (by simp only [lnAbsQBetaRatPrecRound, h])
  · exact Or.inr (by simp only [lnAbsQBetaRatPrecRound, h]; rfl)

theorem lnAbsQGammaFloatRatPrecRound_eq_or (q : AzFloat) (x : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsQGammaFloatRatPrecRound q x p mode).1 = fitRange (roundVal p mode (q.big.toVal.bind fun
        qe => Spec.lnAbsQGamma qe (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true ∨
      (lnAbsQGammaFloatRatPrecRound q x p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsQGammaFloatRatPrecRound_eq_or q.big x p mode with h | h
  · exact Or.inl (by simp only [lnAbsQGammaFloatRatPrecRound, h])
  · exact Or.inr (by simp only [lnAbsQGammaFloatRatPrecRound, h]; rfl)

theorem lnAbsQGammaPrecRound_eq_or (q x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsQGammaPrecRound q x p mode).1 = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        x.big.toVal.bind fun xe => Spec.lnAbsQGamma qe xe)) p mode true ∨
      (lnAbsQGammaPrecRound q x p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [x]) p mode
    (AzBigExpFloat.lnAbsQGammaPrecRound_eq_or q.big x.big p mode)

theorem lnAbsQGammaRatFloatPrecRound_eq_or (q : AzRat) (x : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    (lnAbsQGammaRatFloatPrecRound q x p mode).1 = fitRange (roundVal p mode (x.big.toVal.bind fun
        xe => Spec.lnAbsQGamma (((AzRat.toRat q : ℚ) : ℝ) : EReal) xe)) p mode true ∨
      (lnAbsQGammaRatFloatPrecRound q x p mode).1 = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [x]) p mode
    (AzBigExpFloat.lnAbsQGammaRatFloatPrecRound_eq_or q x.big p mode)

theorem lnAbsQGammaRatPrecRound_eq_or (q x : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (lnAbsQGammaRatPrecRound q x p mode).1 = fitRange (roundVal p mode (Spec.lnAbsQGamma
        (((AzRat.toRat q : ℚ) : ℝ) : EReal) (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true ∨
      (lnAbsQGammaRatPrecRound q x p mode).1 = (nan, .eq) := by
  rcases AzBigExpFloat.lnAbsQGammaRatPrecRound_eq_or q x p mode with h | h
  · exact Or.inl (by simp only [lnAbsQGammaRatPrecRound, h])
  · exact Or.inr (by simp only [lnAbsQGammaRatPrecRound, h]; rfl)

/-- `lnBarnesGPrecRound` is `AzBigExpFloat.lnBarnesGPrecRound` fitted into range; its correctness is
the `ZivSpec` of `AzBigExpFloat.lnBarnesGPrecRound`. -/
theorem lnBarnesGPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    lnBarnesGPrecRound x p mode
      = fitRange (AzBigExpFloat.lnBarnesGPrecRound x.big p mode) p mode true := rfl

/-- `lnBarnesGRatPrecRound` is `AzBigExpFloat.lnBarnesGRatPrecRound` fitted into range; its
correctness is the `ZivSpec` of `AzBigExpFloat.lnBarnesGRatPrecRound`. -/
theorem lnBarnesGRatPrecRound_eq (q : AzRat) (p : ℕ) (mode : RoundingMode) :
    lnBarnesGRatPrecRound q p mode
      = fitRange (AzBigExpFloat.lnBarnesGRatPrecRound q p mode) p mode true := rfl

theorem lnBetaFloatRatPrecRound_eq_or (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnBetaFloatRatPrecRound a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x =>
        Spec.lnBeta x (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      lnBetaFloatRatPrecRound a b p mode = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a] ++ ratZeroSigns [b]) p mode
    (AzBigExpFloat.lnBetaFloatRatPrecRound_eq_or a.big b p mode)

theorem lnBetaPrecRound_eq_or (a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnBetaPrecRound a b p mode = fitRange (liftVal₂ Spec.lnBeta a.big b.big p mode) p mode true ∨
      lnBetaPrecRound a b p mode = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a, b]) p mode
    (AzBigExpFloat.lnBetaPrecRound_eq_or a.big b.big p mode)

theorem lnBetaRatPrecRound_eq_or (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnBetaRatPrecRound a b p mode = fitRange (roundVal p mode (Spec.lnBeta (((AzRat.toRat a : ℚ)
        : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) p mode true ∨
      lnBetaRatPrecRound a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnBetaRatPrecRound_eq_or a b p mode with h | h
  · exact Or.inl (by rw [lnBetaRatPrecRound, h])
  · exact Or.inr (by rw [lnBetaRatPrecRound, h]; rfl)

theorem lnGammaPrecRound_eq_or (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaPrecRound x p mode = fitRange (liftVal Spec.lnGamma x.big p mode) p mode true ∨
      lnGammaPrecRound x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnGammaPrecRound_eq_or x.big p mode with h | h
  · exact Or.inl (by rw [lnGammaPrecRound, h])
  · exact Or.inr (by rw [lnGammaPrecRound, h]; rfl)

theorem lnGammaRatPrecRound_eq_or (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaRatPrecRound q p mode = fitRange (roundVal p mode (Spec.lnGamma (((AzRat.toRat q : ℚ)
        : ℝ) : EReal))) p mode true ∨
      lnGammaRatPrecRound q p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnGammaRatPrecRound_eq_or q p mode with h | h
  · exact Or.inl (by rw [lnGammaRatPrecRound, h])
  · exact Or.inr (by rw [lnGammaRatPrecRound, h]; rfl)

theorem lnQBetaFloatFloatRatPrecRound_eq_or (q a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnQBetaFloatFloatRatPrecRound q a b p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe
        => a.big.toVal.bind fun x => Spec.lnQBeta qe x (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      lnQBetaFloatFloatRatPrecRound q a b p mode = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a] ++ ratZeroSigns [b]) p mode
    (AzBigExpFloat.lnQBetaFloatFloatRatPrecRound_eq_or q.big a.big b p mode)

theorem lnQBetaFloatRatRatPrecRound_eq_or (q : AzFloat) (a b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnQBetaFloatRatRatPrecRound q a b p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe
        => Spec.lnQBeta qe (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ)
        : EReal))) p mode true ∨
      lnQBetaFloatRatRatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnQBetaFloatRatRatPrecRound_eq_or q.big a b p mode with h | h
  · exact Or.inl (by rw [lnQBetaFloatRatRatPrecRound, h])
  · exact Or.inr (by rw [lnQBetaFloatRatRatPrecRound, h]; rfl)

theorem lnQBetaPrecRound_eq_or (q a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnQBetaPrecRound q a b p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        a.big.toVal.bind fun x => b.big.toVal.bind fun y => Spec.lnQBeta qe x y)) p mode true ∨
      lnQBetaPrecRound q a b p mode = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a, b]) p mode
    (AzBigExpFloat.lnQBetaPrecRound_eq_or q.big a.big b.big p mode)

theorem lnQBetaRatFloatFloatPrecRound_eq_or (q : AzRat) (a b : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnQBetaRatFloatFloatPrecRound q a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x
        => b.big.toVal.bind fun y => Spec.lnQBeta (((AzRat.toRat q : ℚ) : ℝ) : EReal) x y))
        p mode true ∨
      lnQBetaRatFloatFloatPrecRound q a b p mode = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a, b]) p mode
    (AzBigExpFloat.lnQBetaRatFloatFloatPrecRound_eq_or q a.big b.big p mode)

theorem lnQBetaRatFloatRatPrecRound_eq_or (q : AzRat) (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnQBetaRatFloatRatPrecRound q a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x =>
        Spec.lnQBeta (((AzRat.toRat q : ℚ) : ℝ) : EReal) x (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      lnQBetaRatFloatRatPrecRound q a b p mode = (nan, .eq) :=
  fitLnPole_eq_or_of (zeroSigns [a] ++ ratZeroSigns [b]) p mode
    (AzBigExpFloat.lnQBetaRatFloatRatPrecRound_eq_or q a.big b p mode)

theorem lnQBetaRatPrecRound_eq_or (q a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnQBetaRatPrecRound q a b p mode = fitRange (roundVal p mode (Spec.lnQBeta (((AzRat.toRat q :
        ℚ) : ℝ) : EReal) (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      lnQBetaRatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnQBetaRatPrecRound_eq_or q a b p mode with h | h
  · exact Or.inl (by rw [lnQBetaRatPrecRound, h])
  · exact Or.inr (by rw [lnQBetaRatPrecRound, h]; rfl)

theorem lnQGammaFloatRatPrecRound_eq_or (q : AzFloat) (x : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnQGammaFloatRatPrecRound q x p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        Spec.lnQGamma qe (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true ∨
      lnQGammaFloatRatPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnQGammaFloatRatPrecRound_eq_or q.big x p mode with h | h
  · exact Or.inl (by rw [lnQGammaFloatRatPrecRound, h])
  · exact Or.inr (by rw [lnQGammaFloatRatPrecRound, h]; rfl)

theorem lnQGammaPrecRound_eq_or (q x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnQGammaPrecRound q x p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        x.big.toVal.bind fun xe => Spec.lnQGamma qe xe)) p mode true ∨
      lnQGammaPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnQGammaPrecRound_eq_or q.big x.big p mode with h | h
  · exact Or.inl (by rw [lnQGammaPrecRound, h])
  · exact Or.inr (by rw [lnQGammaPrecRound, h]; rfl)

theorem lnQGammaRatFloatPrecRound_eq_or (q : AzRat) (x : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    lnQGammaRatFloatPrecRound q x p mode = fitRange (roundVal p mode (x.big.toVal.bind fun xe =>
        Spec.lnQGamma (((AzRat.toRat q : ℚ) : ℝ) : EReal) xe)) p mode true ∨
      lnQGammaRatFloatPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnQGammaRatFloatPrecRound_eq_or q x.big p mode with h | h
  · exact Or.inl (by rw [lnQGammaRatFloatPrecRound, h])
  · exact Or.inr (by rw [lnQGammaRatFloatPrecRound, h]; rfl)

theorem lnQGammaRatPrecRound_eq_or (q x : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnQGammaRatPrecRound q x p mode = fitRange (roundVal p mode (Spec.lnQGamma (((AzRat.toRat q :
        ℚ) : ℝ) : EReal) (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true ∨
      lnQGammaRatPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.lnQGammaRatPrecRound_eq_or q x p mode with h | h
  · exact Or.inl (by rw [lnQGammaRatPrecRound, h])
  · exact Or.inr (by rw [lnQGammaRatPrecRound, h]; rfl)

theorem pochhammerPrecRound_eq (x : AzFloat) (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    pochhammerPrecRound x n p mode = fitRange (liftVal (Spec.pochhammer n) x.big p mode)
        p mode (if x.isZero then x.signBit else true) := by
  rw [pochhammerPrecRound, AzBigExpFloat.pochhammerPrecRound_eq]

theorem pochhammerRatPrecRound_eq (q : AzRat) (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    pochhammerRatPrecRound q n p mode = fitRange (roundVal p mode (Spec.pochhammer n (((AzRat.toRat
        q : ℚ) : ℝ) : EReal))) p mode true := by
  rw [pochhammerRatPrecRound, AzBigExpFloat.pochhammerRatPrecRound_eq]

theorem polygammaRatPrecRound_eq_or (n : ℕ) (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    polygammaRatPrecRound n q p mode = fitRange (roundVal p mode (Spec.polygamma n (((AzRat.toRat q
        : ℚ) : ℝ) : EReal))) p mode true ∨
      polygammaRatPrecRound n q p mode = (nan, .eq) := by
  rcases AzBigExpFloat.polygammaRatLimPrecRound_eq_or n q p mode with h | h
  · exact Or.inl (by rw [polygammaRatPrecRound, h])
  · exact Or.inr (by rw [polygammaRatPrecRound, h]; rfl)

theorem psiZeroPrecRound_eq_or (n p : ℕ) [NeZero p] (mode : RoundingMode) :
    psiZeroPrecRound n p mode = fitRange (roundVal p mode (some ((psiZeroAt n : ℝ) : EReal)))
        p mode true ∨
      psiZeroPrecRound n p mode = (nan, .eq) := by
  rcases AzBigExpFloat.psiZeroPrecRound_eq_or n p mode with h | h
  · exact Or.inl (by rw [psiZeroPrecRound, h])
  · exact Or.inr (by rw [psiZeroPrecRound, h]; rfl)

theorem qBetaFloatFloatRatPrecRound_eq_or (q a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a] ++ ratZeroSigns [b] = []) :
    qBetaFloatFloatRatPrecRound q a b p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe
        => a.big.toVal.bind fun x => Spec.qBeta qe x (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      qBetaFloatFloatRatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qBetaFloatFloatRatLimPrecRound_eq_or q.big a.big b p mode with h | h
  · exact Or.inl (by rw [qBetaFloatFloatRatPrecRound, hz, fitPole_nil, h])
  · exact Or.inr (by rw [qBetaFloatFloatRatPrecRound, hz, fitPole_nil, h]; rfl)

theorem qBetaFloatRatRatPrecRound_eq_or (q : AzFloat) (a b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    qBetaFloatRatRatPrecRound q a b p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        Spec.qBeta qe (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      qBetaFloatRatRatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qBetaFloatRatRatLimPrecRound_eq_or q.big a b p mode with h | h
  · exact Or.inl (by rw [qBetaFloatRatRatPrecRound, h])
  · exact Or.inr (by rw [qBetaFloatRatRatPrecRound, h]; rfl)

theorem qBetaPrecRound_eq_or (q a b : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a, b] = []) :
    qBetaPrecRound q a b p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        a.big.toVal.bind fun x => b.big.toVal.bind fun y => Spec.qBeta qe x y)) p mode true ∨
      qBetaPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qBetaLimPrecRound_eq_or q.big a.big b.big p mode with h | h
  · exact Or.inl (by rw [qBetaPrecRound, hz, fitPole_nil, h])
  · exact Or.inr (by rw [qBetaPrecRound, hz, fitPole_nil, h]; rfl)

theorem qBetaRatFloatFloatPrecRound_eq_or (q : AzRat) (a b : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a, b] = []) :
    qBetaRatFloatFloatPrecRound q a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x =>
        b.big.toVal.bind fun y => Spec.qBeta (((AzRat.toRat q : ℚ) : ℝ) : EReal) x y)) p mode true ∨
      qBetaRatFloatFloatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qBetaRatFloatFloatLimPrecRound_eq_or q a.big b.big p mode with h | h
  · exact Or.inl (by rw [qBetaRatFloatFloatPrecRound, hz, fitPole_nil, h])
  · exact Or.inr (by rw [qBetaRatFloatFloatPrecRound, hz, fitPole_nil, h]; rfl)

theorem qBetaRatFloatRatPrecRound_eq_or (q : AzRat) (a : AzFloat) (b : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hz : zeroSigns [a] ++ ratZeroSigns [b] = []) :
    qBetaRatFloatRatPrecRound q a b p mode = fitRange (roundVal p mode (a.big.toVal.bind fun x =>
        Spec.qBeta (((AzRat.toRat q : ℚ) : ℝ) : EReal) x (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      qBetaRatFloatRatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qBetaRatFloatRatLimPrecRound_eq_or q a.big b p mode with h | h
  · exact Or.inl (by rw [qBetaRatFloatRatPrecRound, hz, fitPole_nil, h])
  · exact Or.inr (by rw [qBetaRatFloatRatPrecRound, hz, fitPole_nil, h]; rfl)

theorem qBetaRatPrecRound_eq_or (q a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    qBetaRatPrecRound q a b p mode = fitRange (roundVal p mode (Spec.qBeta (((AzRat.toRat q : ℚ)
        : ℝ) : EReal) (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)))
        p mode true ∨
      qBetaRatPrecRound q a b p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qBetaRatLimPrecRound_eq_or q a b p mode with h | h
  · exact Or.inl (by rw [qBetaRatPrecRound, h])
  · exact Or.inr (by rw [qBetaRatPrecRound, h]; rfl)

theorem qGammaFloatRatPrecRound_eq_or (q : AzFloat) (x : AzRat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hx : x.num ≠ 0) :
    qGammaFloatRatPrecRound q x p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        Spec.qGamma qe (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true ∨
      qGammaFloatRatPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qGammaFloatRatLimPrecRound_eq_or q.big x p mode with h | h
  · exact Or.inl (by rw [qGammaFloatRatPrecRound, ite_eq_right hx, h])
  · exact Or.inr (by rw [qGammaFloatRatPrecRound, ite_eq_right hx, h]; rfl)

theorem qGammaPrecRound_eq_or (q x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.isZero = false) :
    qGammaPrecRound q x p mode = fitRange (roundVal p mode (q.big.toVal.bind fun qe =>
        x.big.toVal.bind fun xe => Spec.qGamma qe xe)) p mode true ∨
      qGammaPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qGammaLimPrecRound_eq_or q.big x.big p mode with h | h
  · exact Or.inl (by rw [qGammaPrecRound, ite_eq_right (by simp [hx]), h])
  · exact Or.inr (by rw [qGammaPrecRound, ite_eq_right (by simp [hx]), h]; rfl)

theorem qGammaRatFloatPrecRound_eq_or (q : AzRat) (x : AzFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode)
    (hx : x.isZero = false) :
    qGammaRatFloatPrecRound q x p mode = fitRange (roundVal p mode (x.big.toVal.bind fun xe =>
        Spec.qGamma (((AzRat.toRat q : ℚ) : ℝ) : EReal) xe)) p mode true ∨
      qGammaRatFloatPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qGammaRatFloatLimPrecRound_eq_or q x.big p mode with h | h
  · exact Or.inl (by rw [qGammaRatFloatPrecRound, ite_eq_right (by simp [hx]), h])
  · exact Or.inr (by rw [qGammaRatFloatPrecRound, ite_eq_right (by simp [hx]), h]; rfl)

theorem qGammaRatPrecRound_eq_or (q x : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : x.num ≠ 0) :
    qGammaRatPrecRound q x p mode = fitRange (roundVal p mode (Spec.qGamma (((AzRat.toRat q : ℚ)
        : ℝ) : EReal) (((AzRat.toRat x : ℚ) : ℝ) : EReal))) p mode true ∨
      qGammaRatPrecRound q x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.qGammaRatLimPrecRound_eq_or q x p mode with h | h
  · exact Or.inl (by rw [qGammaRatPrecRound, ite_eq_right hx, h])
  · exact Or.inr (by rw [qGammaRatPrecRound, ite_eq_right hx, h]; rfl)

theorem reciprocalGammaPrecRound_eq_or (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaPrecRound x p mode = fitRange (liftVal Spec.reciprocalGamma x.big p mode)
        p mode (if x.isZero then x.signBit else true) ∨
      reciprocalGammaPrecRound x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.reciprocalGammaPrecRound_eq_or x.big p mode with h | h
  · exact Or.inl (by rw [reciprocalGammaPrecRound, h])
  · exact Or.inr (by rw [reciprocalGammaPrecRound, h]; rfl)

theorem reciprocalGammaRatPrecRound_eq_or (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaRatPrecRound q p mode = fitRange (roundVal p mode (Spec.reciprocalGamma
        (((AzRat.toRat q : ℚ) : ℝ) : EReal))) p mode true ∨
      reciprocalGammaRatPrecRound q p mode = (nan, .eq) := by
  rcases AzBigExpFloat.reciprocalGammaRatPrecRound_eq_or q p mode with h | h
  · exact Or.inl (by rw [reciprocalGammaRatPrecRound, h])
  · exact Or.inr (by rw [reciprocalGammaRatPrecRound, h]; rfl)

theorem treeT0PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    treeT0PrecRound x p mode
      = fitRange (liftVal Spec.treeT0 x.big p mode) p mode x.signBit := by
  rw [treeT0PrecRound, AzBigExpFloat.treeT0PrecRound_eq]

theorem treeT0RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    treeT0RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.treeT0 (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [treeT0RatPrecRound, AzBigExpFloat.treeT0RatPrecRound_eq]

theorem treeTm1PrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    treeTm1PrecRound x p mode
      = fitRange (liftVal Spec.treeTm1 x.big p mode) p mode true := by
  rw [treeTm1PrecRound, AzBigExpFloat.treeTm1PrecRound_eq]

theorem treeTm1RatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    treeTm1RatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.treeTm1 (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [treeTm1RatPrecRound, AzBigExpFloat.treeTm1RatPrecRound_eq]

theorem wrightOmegaPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    wrightOmegaPrecRound x p mode
      = fitRange (liftVal Spec.wrightOmega x.big p mode) p mode true := by
  rw [wrightOmegaPrecRound, AzBigExpFloat.wrightOmegaPrecRound_eq]

theorem wrightOmegaRatPrecRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    wrightOmegaRatPrecRound q p mode
      = fitRange (roundVal p mode (Spec.wrightOmega (((AzRat.toRat q : ℚ) : ℝ) : EReal)))
          p mode true := by
  rw [wrightOmegaRatPrecRound, AzBigExpFloat.wrightOmegaRatPrecRound_eq]

theorem polygammaPrecRound_eq_or (n : ℕ) (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx : (x.negZero && n % 2 == 0) = false) :
    polygammaPrecRound n x p mode
        = fitRange (liftVal (Spec.polygamma n) x.big p mode) p mode true ∨
      polygammaPrecRound n x p mode = (nan, .eq) := by
  rcases AzBigExpFloat.polygammaLimPrecRound_eq_or n x.big p mode with h | h
  · exact Or.inl (by simp only [polygammaPrecRound, hx, Bool.false_eq_true, ↓reduceIte, h])
  · exact Or.inr (by simp only [polygammaPrecRound, hx, Bool.false_eq_true, ↓reduceIte, h]; rfl)

/-- For even `n`, `ψ⁽ⁿ⁾(−0)` is the reflection of `ψ⁽ⁿ⁾(+0)`. -/
theorem polygammaPrecRound_of_negZero (n : ℕ) (x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.negZero = true) (hn : n % 2 = 0) :
    polygammaPrecRound n x p mode = reflectNeg (polygammaPrecRound n posZero p) mode := by
  simp only [polygammaPrecRound, hx, hn]
  rfl

theorem trigammaPrecRound_eq (x : AzFloat) (p : ℕ) (mode : RoundingMode) :
    trigammaPrecRound x p mode = polygammaPrecRound 1 x p mode := rfl

theorem trigammaRatPrecRound_eq (q : AzRat) (p : ℕ) (mode : RoundingMode) :
    trigammaRatPrecRound q p mode = polygammaRatPrecRound 1 q p mode := rfl

/-- `Γ_q(±0) = ±∞` for a positive finite base, `NaN` otherwise. -/
theorem qGammaPrecRound_of_isZero (q x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.isZero = true) :
    qGammaPrecRound q x p mode = if qBaseOk q then (infinity x.signBit, .eq) else (nan, .eq) := by
  rw [qGammaPrecRound, ite_eq_left hx]
  rfl

/-- `Γ_q(±0) = ±∞` for a positive rational base, `NaN` otherwise. -/
theorem qGammaRatFloatPrecRound_of_isZero (q : AzRat) (x : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hx : x.isZero = true) :
    qGammaRatFloatPrecRound q x p mode
      = if qRatBaseOk q then (infinity x.signBit, .eq) else (nan, .eq) := by
  rw [qGammaRatFloatPrecRound, ite_eq_left hx]
  rfl

/-- `Γ_q(0) = +∞` (a rational `0` is `+0`) for a positive finite base, `NaN` otherwise. -/
theorem qGammaFloatRatPrecRound_of_zero (q : AzFloat) (x : AzRat) (p : ℕ) (mode : RoundingMode)
    (hx : x.num = 0) :
    qGammaFloatRatPrecRound q x p mode = if qBaseOk q then (posInfinity, .eq) else (nan, .eq) := by
  rw [qGammaFloatRatPrecRound, ite_eq_left hx]
  rfl

/-- `Γ_q(0) = +∞` for a positive rational base, `NaN` otherwise. -/
theorem qGammaRatPrecRound_of_zero (q x : AzRat) (p : ℕ) (mode : RoundingMode) (hx : x.num = 0) :
    qGammaRatPrecRound q x p mode = if qRatBaseOk q then (posInfinity, .eq) else (nan, .eq) := by
  rw [qGammaRatPrecRound, ite_eq_left hx]
  rfl

/-- At a zero argument, `B(a, b)` is `fitPole` of the limit from the right: `±∞` by the sign of
the zero (`fitPole_cons_infinity`). -/
theorem betaPrecRound_eq_fitPole (a b : AzFloat) (p : ℕ) (mode : RoundingMode) :
    betaPrecRound a b p mode
      = fitPole (zeroSigns [a, b]) (AzBigExpFloat.betaLimPrecRound a.big b.big p mode) p mode :=
  rfl

/-- `ln |B(a, b)|` and the sign of `B(a, b)`: at a zero argument the sign of the zero. -/
theorem lnAbsBetaPrecRound_eq_fitLnAbsPole (a b : AzFloat) (p : ℕ) (mode : RoundingMode) :
    lnAbsBetaPrecRound a b p mode
      = fitLnAbsPole (zeroSigns [a, b]) (AzBigExpFloat.lnAbsBetaPrecRound a.big b.big p mode) p
          mode :=
  rfl

end Azurite.AzFloat
