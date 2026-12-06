/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Trig
public import Azurite.AzBigExpFloat.Agm
public import Azurite.AzBigExpFloat.BarnesG
public import Azurite.AzBigExpFloat.BarnesGRat
public import Azurite.AzBigExpFloat.Beta
public import Azurite.AzBigExpFloat.BetaFloatRat
public import Azurite.AzBigExpFloat.BetaRat
public import Azurite.AzBigExpFloat.Digamma
public import Azurite.AzBigExpFloat.DigammaRat
public import Azurite.AzBigExpFloat.Factorial
public import Azurite.AzBigExpFloat.FallingFactorial
public import Azurite.AzBigExpFloat.Gamma
public import Azurite.AzBigExpFloat.GammaExtremum
public import Azurite.AzBigExpFloat.GammaRat
public import Azurite.AzBigExpFloat.GenPochhammer
public import Azurite.AzBigExpFloat.GenPochhammerRat
public import Azurite.AzBigExpFloat.LambertW
public import Azurite.AzBigExpFloat.LnBarnesG
public import Azurite.AzBigExpFloat.LnBeta
public import Azurite.AzBigExpFloat.LnBetaRat
public import Azurite.AzBigExpFloat.LnGamma
public import Azurite.AzBigExpFloat.LnGammaRat
public import Azurite.AzBigExpFloat.LnQBeta
public import Azurite.AzBigExpFloat.LnQGamma
public import Azurite.AzBigExpFloat.Pochhammer
public import Azurite.AzBigExpFloat.PochhammerRat
public import Azurite.AzBigExpFloat.Polygamma
public import Azurite.AzBigExpFloat.PolygammaRat
public import Azurite.AzBigExpFloat.PsiZero
public import Azurite.AzBigExpFloat.QBeta
public import Azurite.AzBigExpFloat.QGamma
public import Azurite.AzBigExpFloat.TreeT
public import Azurite.AzBigExpFloat.WrightOmega

@[expose] public section

/-!
# Special functions on `AzFloat`

The `Γ` family, `ψ` and the polygamma functions, Beta, the Pochhammer symbols and factorials,
Barnes `G`, the `q`-gamma and `q`-beta functions and their logarithms, Lambert `W`, the tree
functions, Wright `ω`, the AGM and the constants `gammaExtremum`, `psiZero`: each is the
`AzBigExpFloat` function followed by `fitRange`.

Signed zeros: Malachite documents `Γ(±0) = ±∞` (`Γ(−0)` is the reflection of `Γ(+0)`),
`1/Γ(±0) = ±0` with `1/Γ` of a negative integer `+0`, `ln|Γ|(−0)` with sign `false`, and
`W₀(±0) = T₀(±0) = ±0`. For the functions Malachite does not have, the same principle decides:
`ψ(±0) = ∓∞` and `ψ⁽ⁿ⁾(±0) = ∓∞` for even `n` (`ψ⁽ⁿ⁾(x) ≈ (−1)ⁿ⁺¹ n!/xⁿ⁺¹`), `G(±0) = ±0`
(and the sign `false` of `ln |G|` at `−0`), `(±0)ₙ = ±0`, the falling factorial at `±0` takes
the sign of `x(−1)(−2)⋯`, and `(±0)_y = ±0 · sign Γ(y)`. `B(a, b)`, `B_q(a, b)` and `Γ_q(a)` have
a pole `≈ 1/a` at a zero argument `a`: `±∞` by the sign of the zero (of both zeros, `NaN` for
zeros of opposite signs; `fitPole`), the sign `false` of `ln |B|` at a negative pole, and
`ln B = +∞` as `ln Γ(−0)` (`fitLnPole`). A rational `0` is `+0`. Every other exact zero is `+0`,
and the other arguments' zero signs do not matter. Where `AzBigExpFloat` answers `NaN` at a pole
at `0` (its rule without a negative zero), these functions use its `…LimPrecRound` version,
which gives the limit from the right. Most of these functions are
fuel-bounded in `AzBigExpFloat`, and their theorems keep its "correctly rounded or `NaN`" form.
-/

namespace Azurite.AzFloat

/-! ### Poles at zero arguments -/

/-- The signs of the zero arguments among `xs` (`true` for `+0`). -/
def zeroSigns (xs : List AzFloat) : List Bool := (xs.filter (·.isZero)).map (·.signBit)

/-- The signs of the zero arguments among the rationals `qs`: a rational `0` is `+0`. -/
def ratZeroSigns (qs : List AzRat) : List Bool := (qs.filter (·.num == 0)).map fun _ => true

/-- `r` fitted into range, for a function with a pole `≈ 1/a` at each zero argument `a`
(`B(a, b)`, `B_q(a, b)`), given the signs `zs` of the zero arguments: where `r` is that pole
(`+∞`, the limit from the right), the result is `±∞` by the common sign of the zeros, and `NaN`
for zeros of opposite signs (the limit depends on the direction). -/
def fitPole (zs : List Bool) (r : AzBigExpFloat × Ordering) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  match zs with
  | [] => fitRange r p mode true
  | s :: rest =>
    match r.1 with
    | .infinity _ => if rest.all (· == s) then (infinity s, .eq) else (nan, .eq)
    | _ => fitRange r p mode true

/-- `r` fitted into range, for the logarithm of a function with a pole `≈ 1/a` at each zero
argument `a`: the value `+∞` there stays (as `ln Γ(−0) = +∞`), except for zeros of opposite
signs, where `|B|` has no limit and the result is `NaN`. -/
def fitLnPole (zs : List Bool) (r : AzBigExpFloat × Ordering) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  match zs with
  | [] => fitRange r p mode true
  | s :: rest =>
    match r.1 with
    | .infinity true => if rest.all (· == s) then fitRange r p mode true else (nan, .eq)
    | _ => fitRange r p mode true

/-- `ln |f|` and the sign of `f` (`fitLnPole`), for a function with a pole `≈ 1/a` at each zero
argument: at the pole the sign is the common sign of the zeros. -/
def fitLnAbsPole (zs : List Bool) (r : (AzBigExpFloat × Ordering) × Bool) (p : Nat)
    (mode : RoundingMode) : (AzFloat × Ordering) × Bool :=
  (fitLnPole zs r.1 p mode,
    match zs, r.1.1 with
    | s :: rest, .infinity true => if rest.all (· == s) then s else true
    | _, _ => r.2)

/-- A base of the `q`-gamma function: positive and finite. -/
def qBaseOk (q : AzFloat) : Bool := q.big.isFinite && AzBigExpFloat.lt .zero q.big

/-- A rational base of the `q`-gamma function: positive. -/
def qRatBaseOk (q : AzRat) : Bool := q.sign && q.num != 0

/-- `Γ_q(±0) = ±∞` for a valid base (`Γ_q(x) ≈ (1 − q)/(x ln (1/q))`, a pole with a positive
residue in every base, `Γ(±0)` at `q = 1`), and `NaN` otherwise. -/
def qGammaAtZero (baseOk s : Bool) : AzFloat × Ordering :=
  if baseOk then (infinity s, .eq) else (nan, .eq)

/-- `AzBigExpFloat.agmFloatRatPrecRound` fitted into the range of `AzFloat`. -/
def agmFloatRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.agmFloatRatPrecRound x.big q p mode) p mode true

/-- `AzBigExpFloat.agmPrecRound` fitted into the range of `AzFloat`. -/
def agmPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.agmPrecRound x.big y.big p mode) p mode true

/-- `AzBigExpFloat.agmRatPrecRound` fitted into the range of `AzFloat`. -/
def agmRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.agmRatPrecRound q₁ q₂ p mode) p mode true

/-- `AzBigExpFloat.barnesGPrecRound` fitted into the range of `AzFloat`. -/
def barnesGPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.barnesGPrecRound x.big p mode)
      p mode (if x.isZero then x.signBit else true)

/-- `AzBigExpFloat.barnesGRatPrecRound` fitted into the range of `AzFloat`. -/
def barnesGRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.barnesGRatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.betaFloatRatLimPrecRound` fitted into the range of `AzFloat`. -/
def betaFloatRatPrecRound (a : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.betaFloatRatLimPrecRound a.big b p mode)
    p mode

/-- `AzBigExpFloat.betaLimPrecRound` fitted into the range of `AzFloat`. -/
def betaPrecRound (a b : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitPole (zeroSigns [a, b]) (AzBigExpFloat.betaLimPrecRound a.big b.big p mode) p mode

/-- `AzBigExpFloat.betaRatLimPrecRound` fitted into the range of `AzFloat`. -/
def betaRatPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.betaRatLimPrecRound a b p mode) p mode true

/-- `AzBigExpFloat.digammaLimPrecRound` fitted into the range of `AzFloat`. -/
def digammaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.digammaLimPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.digammaLimPrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.digammaRatLimPrecRound` fitted into the range of `AzFloat`. -/
def digammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.digammaRatLimPrecRound q p mode) p mode true

/-- `AzBigExpFloat.factorialPrecRound` fitted into the range of `AzFloat`. -/
def factorialPrecRound (n : AzNat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.factorialPrecRound n p mode) p mode true

/-- `AzBigExpFloat.fallingFactorialPrecRound` fitted into the range of `AzFloat`. -/
def fallingFactorialPrecRound (x : AzFloat) (n p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.fallingFactorialPrecRound x.big n p mode)
      p mode (if x.isZero then x.signBit == ((n - 1) % 2 == 0) else true)

/-- `AzBigExpFloat.fallingFactorialRatPrecRound` fitted into the range of `AzFloat`. -/
def fallingFactorialRatPrecRound (q : AzRat) (n p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.fallingFactorialRatPrecRound q n p mode) p mode true

/-- `AzBigExpFloat.gammaExtremumPrecRound` fitted into the range of `AzFloat`. -/
def gammaExtremumPrecRound (n p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gammaExtremumPrecRound n p mode) p mode true

/-- `AzBigExpFloat.gammaPrecRound` fitted into the range of `AzFloat` (Malachite's
`gamma_prec_round`); `Γ(±0) = ±∞`, where `AzBigExpFloat` gives `NaN`. -/
def gammaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.isZero then (infinity x.signBit, .eq)
  else fitRange (AzBigExpFloat.gammaPrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.gammaRatPrecRound` fitted into the range of `AzFloat` (Malachite's
`gamma_rational_prec_round`); `Γ(0) = +∞`, where `AzBigExpFloat` gives `NaN`. -/
def gammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if q.num = 0 then (posInfinity, .eq)
  else fitRange (AzBigExpFloat.gammaRatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.genPochhammerPrecRound` fitted into the range of `AzFloat`. -/
def genPochhammerPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.genPochhammerPrecRound x.big y.big p mode)
      p mode (if x.isZero then x.signBit == AzBigExpFloat.gammaSign y.big else true)

/-- `AzBigExpFloat.genPochhammerRatPrecRound` fitted into the range of `AzFloat`. -/
def genPochhammerRatPrecRound (x y : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.genPochhammerRatPrecRound x y p mode) p mode true

/-- `AzBigExpFloat.lambertW0PrecRound` fitted into the range of `AzFloat` (Malachite's
`lambert_w0_prec_round`). -/
def lambertW0PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lambertW0PrecRound x.big p mode) p mode x.signBit

/-- `AzBigExpFloat.lambertW0RatPrecRound` fitted into the range of `AzFloat` (Malachite's
`lambert_w0_rational_prec_round`). -/
def lambertW0RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lambertW0RatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.lambertWm1PrecRound` fitted into the range of `AzFloat` (Malachite's
`lambert_w_minus_1_prec_round`). -/
def lambertWm1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lambertWm1PrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.lambertWm1RatPrecRound` fitted into the range of `AzFloat` (Malachite's
`lambert_w_minus_1_rational_prec_round`). -/
def lambertWm1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lambertWm1RatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.lnAbsBarnesGPrecRound` fitted into the range of `AzFloat`. The `Bool` is the sign
of the function value (`true` for positive). -/
def lnAbsBarnesGPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsBarnesGPrecRound x.big p mode
  (fitRange r.1 p mode true, if x.negZero then false else r.2)

/-- `AzBigExpFloat.lnAbsBarnesGRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is the
sign of the function value (`true` for positive). -/
def lnAbsBarnesGRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsBarnesGRatPrecRound q p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnAbsBetaFloatRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is the
sign of the function value (`true` for positive). -/
def lnAbsBetaFloatRatPrecRound (a : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : (AzFloat × Ordering) × Bool :=
  fitLnAbsPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.lnAbsBetaFloatRatPrecRound a.big b p mode) p mode

/-- `AzBigExpFloat.lnAbsBetaPrecRound` fitted into the range of `AzFloat`. The `Bool` is the sign of
the function value (`true` for positive). -/
def lnAbsBetaPrecRound (a b : AzFloat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  fitLnAbsPole (zeroSigns [a, b]) (AzBigExpFloat.lnAbsBetaPrecRound a.big b.big p mode) p mode

/-- `AzBigExpFloat.lnAbsBetaRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is the sign
of the function value (`true` for positive). -/
def lnAbsBetaRatPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsBetaRatPrecRound a b p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnAbsGammaPrecRound` fitted into the range of `AzFloat` (Malachite's
`ln_abs_gamma_prec_round`). The `Bool` is the sign of the function value (`true` for positive). -/
def lnAbsGammaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsGammaPrecRound x.big p mode
  (fitRange r.1 p mode true, if x.negZero then false else r.2)

/-- `AzBigExpFloat.lnAbsGammaRatPrecRound` fitted into the range of `AzFloat` (Malachite's
`ln_abs_gamma_rational_prec_round`). The `Bool` is the sign of the function value (`true` for
positive). -/
def lnAbsGammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsGammaRatPrecRound q p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnAbsQBetaFloatFloatRatPrecRound` fitted into the range of `AzFloat`. The `Bool`
is the sign of the function value (`true` for positive). -/
def lnAbsQBetaFloatFloatRatPrecRound (q a : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : (AzFloat × Ordering) × Bool :=
  fitLnAbsPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.lnAbsQBetaFloatFloatRatPrecRound q.big a.big b p mode) p mode

/-- `AzBigExpFloat.lnAbsQBetaFloatRatRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is
the sign of the function value (`true` for positive). -/
def lnAbsQBetaFloatRatRatPrecRound (q : AzFloat) (a b : AzRat) (p : Nat) (mode : RoundingMode)
    : (AzFloat × Ordering) × Bool :=
  let r := AzBigExpFloat.lnAbsQBetaFloatRatRatPrecRound q.big a b p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnAbsQBetaPrecRound` fitted into the range of `AzFloat`. The `Bool` is the sign
of the function value (`true` for positive). -/
def lnAbsQBetaPrecRound (q a b : AzFloat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  fitLnAbsPole (zeroSigns [a, b])
    (AzBigExpFloat.lnAbsQBetaPrecRound q.big a.big b.big p mode) p mode

/-- `AzBigExpFloat.lnAbsQBetaRatFloatFloatPrecRound` fitted into the range of `AzFloat`. The `Bool`
is the sign of the function value (`true` for positive). -/
def lnAbsQBetaRatFloatFloatPrecRound (q : AzRat) (a b : AzFloat) (p : Nat) (mode : RoundingMode)
    : (AzFloat × Ordering) × Bool :=
  fitLnAbsPole (zeroSigns [a, b])
    (AzBigExpFloat.lnAbsQBetaRatFloatFloatPrecRound q a.big b.big p mode) p mode

/-- `AzBigExpFloat.lnAbsQBetaRatFloatRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is
the sign of the function value (`true` for positive). -/
def lnAbsQBetaRatFloatRatPrecRound (q : AzRat) (a : AzFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : (AzFloat × Ordering) × Bool :=
  fitLnAbsPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.lnAbsQBetaRatFloatRatPrecRound q a.big b p mode) p mode

/-- `AzBigExpFloat.lnAbsQBetaRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is the
sign of the function value (`true` for positive). -/
def lnAbsQBetaRatPrecRound (q a b : AzRat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsQBetaRatPrecRound q a b p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnAbsQGammaFloatRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is
the sign of the function value (`true` for positive). -/
def lnAbsQGammaFloatRatPrecRound (q : AzFloat) (x : AzRat) (p : Nat) (mode : RoundingMode)
    : (AzFloat × Ordering) × Bool :=
  let r := AzBigExpFloat.lnAbsQGammaFloatRatPrecRound q.big x p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnAbsQGammaPrecRound` fitted into the range of `AzFloat`. The `Bool` is the sign
of the function value (`true` for positive). -/
def lnAbsQGammaPrecRound (q x : AzFloat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  fitLnAbsPole (zeroSigns [x]) (AzBigExpFloat.lnAbsQGammaPrecRound q.big x.big p mode) p mode

/-- `AzBigExpFloat.lnAbsQGammaRatFloatPrecRound` fitted into the range of `AzFloat`. The `Bool` is
the sign of the function value (`true` for positive). -/
def lnAbsQGammaRatFloatPrecRound (q : AzRat) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : (AzFloat × Ordering) × Bool :=
  fitLnAbsPole (zeroSigns [x]) (AzBigExpFloat.lnAbsQGammaRatFloatPrecRound q x.big p mode) p mode

/-- `AzBigExpFloat.lnAbsQGammaRatPrecRound` fitted into the range of `AzFloat`. The `Bool` is the
sign of the function value (`true` for positive). -/
def lnAbsQGammaRatPrecRound (q x : AzRat) (p : Nat) (mode : RoundingMode) : (AzFloat × Ordering)
    × Bool :=
  let r := AzBigExpFloat.lnAbsQGammaRatPrecRound q x p mode
  (fitRange r.1 p mode true, r.2)

/-- `AzBigExpFloat.lnBarnesGPrecRound` fitted into the range of `AzFloat`. -/
def lnBarnesGPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnBarnesGPrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.lnBarnesGRatPrecRound` fitted into the range of `AzFloat`. -/
def lnBarnesGRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnBarnesGRatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.lnBetaFloatRatPrecRound` fitted into the range of `AzFloat`. -/
def lnBetaFloatRatPrecRound (a : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitLnPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.lnBetaFloatRatPrecRound a.big b p mode) p mode

/-- `AzBigExpFloat.lnBetaPrecRound` fitted into the range of `AzFloat`. -/
def lnBetaPrecRound (a b : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitLnPole (zeroSigns [a, b]) (AzBigExpFloat.lnBetaPrecRound a.big b.big p mode) p mode

/-- `AzBigExpFloat.lnBetaRatPrecRound` fitted into the range of `AzFloat`. -/
def lnBetaRatPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnBetaRatPrecRound a b p mode) p mode true

/-- `AzBigExpFloat.lnGammaPrecRound` fitted into the range of `AzFloat` (Malachite's
`ln_gamma_prec_round`). -/
def lnGammaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnGammaPrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.lnGammaRatPrecRound` fitted into the range of `AzFloat` (Malachite's
`ln_gamma_rational_prec_round`). -/
def lnGammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnGammaRatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.lnQBetaFloatFloatRatPrecRound` fitted into the range of `AzFloat`. -/
def lnQBetaFloatFloatRatPrecRound (q a : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitLnPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.lnQBetaFloatFloatRatPrecRound q.big a.big b p mode) p mode

/-- `AzBigExpFloat.lnQBetaFloatRatRatPrecRound` fitted into the range of `AzFloat`. -/
def lnQBetaFloatRatRatPrecRound (q : AzFloat) (a b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnQBetaFloatRatRatPrecRound q.big a b p mode) p mode true

/-- `AzBigExpFloat.lnQBetaPrecRound` fitted into the range of `AzFloat`. -/
def lnQBetaPrecRound (q a b : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitLnPole (zeroSigns [a, b]) (AzBigExpFloat.lnQBetaPrecRound q.big a.big b.big p mode) p mode

/-- `AzBigExpFloat.lnQBetaRatFloatFloatPrecRound` fitted into the range of `AzFloat`. -/
def lnQBetaRatFloatFloatPrecRound (q : AzRat) (a b : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitLnPole (zeroSigns [a, b])
    (AzBigExpFloat.lnQBetaRatFloatFloatPrecRound q a.big b.big p mode) p mode

/-- `AzBigExpFloat.lnQBetaRatFloatRatPrecRound` fitted into the range of `AzFloat`. -/
def lnQBetaRatFloatRatPrecRound (q : AzRat) (a : AzFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzFloat × Ordering :=
  fitLnPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.lnQBetaRatFloatRatPrecRound q a.big b p mode) p mode

/-- `AzBigExpFloat.lnQBetaRatPrecRound` fitted into the range of `AzFloat`. -/
def lnQBetaRatPrecRound (q a b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnQBetaRatPrecRound q a b p mode) p mode true

/-- `AzBigExpFloat.lnQGammaFloatRatPrecRound` fitted into the range of `AzFloat`. -/
def lnQGammaFloatRatPrecRound (q : AzFloat) (x : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnQGammaFloatRatPrecRound q.big x p mode) p mode true

/-- `AzBigExpFloat.lnQGammaPrecRound` fitted into the range of `AzFloat`. -/
def lnQGammaPrecRound (q x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnQGammaPrecRound q.big x.big p mode) p mode true

/-- `AzBigExpFloat.lnQGammaRatFloatPrecRound` fitted into the range of `AzFloat`. -/
def lnQGammaRatFloatPrecRound (q : AzRat) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnQGammaRatFloatPrecRound q x.big p mode) p mode true

/-- `AzBigExpFloat.lnQGammaRatPrecRound` fitted into the range of `AzFloat`. -/
def lnQGammaRatPrecRound (q x : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lnQGammaRatPrecRound q x p mode) p mode true

/-- `AzBigExpFloat.pochhammerPrecRound` fitted into the range of `AzFloat`. -/
def pochhammerPrecRound (x : AzFloat) (n p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pochhammerPrecRound x.big n p mode)
      p mode (if x.isZero then x.signBit else true)

/-- `AzBigExpFloat.pochhammerRatPrecRound` fitted into the range of `AzFloat`. -/
def pochhammerRatPrecRound (q : AzRat) (n p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.pochhammerRatPrecRound q n p mode) p mode true

/-- `AzBigExpFloat.polygammaRatLimPrecRound` fitted into the range of `AzFloat`. -/
def polygammaRatPrecRound (n : Nat) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.polygammaRatLimPrecRound n q p mode) p mode true

/-- `AzBigExpFloat.psiZeroPrecRound` fitted into the range of `AzFloat`. -/
def psiZeroPrecRound (n p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.psiZeroPrecRound n p mode) p mode true

/-- `AzBigExpFloat.qBetaFloatFloatRatLimPrecRound` fitted into the range of `AzFloat`. -/
def qBetaFloatFloatRatPrecRound (q a : AzFloat) (b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.qBetaFloatFloatRatLimPrecRound q.big a.big b p mode) p mode

/-- `AzBigExpFloat.qBetaFloatRatRatLimPrecRound` fitted into the range of `AzFloat`. -/
def qBetaFloatRatRatPrecRound (q : AzFloat) (a b : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.qBetaFloatRatRatLimPrecRound q.big a b p mode) p mode true

/-- `AzBigExpFloat.qBetaLimPrecRound` fitted into the range of `AzFloat`. -/
def qBetaPrecRound (q a b : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitPole (zeroSigns [a, b]) (AzBigExpFloat.qBetaLimPrecRound q.big a.big b.big p mode) p mode

/-- `AzBigExpFloat.qBetaRatFloatFloatLimPrecRound` fitted into the range of `AzFloat`. -/
def qBetaRatFloatFloatPrecRound (q : AzRat) (a b : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitPole (zeroSigns [a, b])
    (AzBigExpFloat.qBetaRatFloatFloatLimPrecRound q a.big b.big p mode) p mode

/-- `AzBigExpFloat.qBetaRatFloatRatLimPrecRound` fitted into the range of `AzFloat`. -/
def qBetaRatFloatRatPrecRound (q : AzRat) (a : AzFloat) (b : AzRat) (p : Nat)
    (mode : RoundingMode) : AzFloat × Ordering :=
  fitPole (zeroSigns [a] ++ ratZeroSigns [b])
    (AzBigExpFloat.qBetaRatFloatRatLimPrecRound q a.big b p mode) p mode

/-- `AzBigExpFloat.qBetaRatLimPrecRound` fitted into the range of `AzFloat`. -/
def qBetaRatPrecRound (q a b : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.qBetaRatLimPrecRound q a b p mode) p mode true

/-- `AzBigExpFloat.qGammaFloatRatLimPrecRound` fitted into the range of `AzFloat`. -/
def qGammaFloatRatPrecRound (q : AzFloat) (x : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if x.num = 0 then qGammaAtZero (qBaseOk q) true
  else fitRange (AzBigExpFloat.qGammaFloatRatLimPrecRound q.big x p mode) p mode true

/-- `AzBigExpFloat.qGammaLimPrecRound` fitted into the range of `AzFloat`. -/
def qGammaPrecRound (q x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.isZero then qGammaAtZero (qBaseOk q) x.signBit
  else fitRange (AzBigExpFloat.qGammaLimPrecRound q.big x.big p mode) p mode true

/-- `AzBigExpFloat.qGammaRatFloatLimPrecRound` fitted into the range of `AzFloat`. -/
def qGammaRatFloatPrecRound (q : AzRat) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if x.isZero then qGammaAtZero (qRatBaseOk q) x.signBit
  else fitRange (AzBigExpFloat.qGammaRatFloatLimPrecRound q x.big p mode) p mode true

/-- `AzBigExpFloat.qGammaRatLimPrecRound` fitted into the range of `AzFloat`. -/
def qGammaRatPrecRound (q x : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.num = 0 then qGammaAtZero (qRatBaseOk q) true
  else fitRange (AzBigExpFloat.qGammaRatLimPrecRound q x p mode) p mode true

/-- `AzBigExpFloat.reciprocalGammaPrecRound` fitted into the range of `AzFloat` (Malachite's
`reciprocal_gamma_prec_round`). -/
def reciprocalGammaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.reciprocalGammaPrecRound x.big p mode)
      p mode (if x.isZero then x.signBit else true)

/-- `AzBigExpFloat.reciprocalGammaRatPrecRound` fitted into the range of `AzFloat` (Malachite's
`reciprocal_gamma_rational_prec_round`). -/
def reciprocalGammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.reciprocalGammaRatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.treeT0PrecRound` fitted into the range of `AzFloat` (Malachite's
`tree_t0_prec_round`). -/
def treeT0PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.treeT0PrecRound x.big p mode) p mode x.signBit

/-- `AzBigExpFloat.treeT0RatPrecRound` fitted into the range of `AzFloat` (Malachite's
`tree_t0_rational_prec_round`). -/
def treeT0RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.treeT0RatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.treeTm1PrecRound` fitted into the range of `AzFloat` (Malachite's
`tree_t_minus_1_prec_round`). -/
def treeTm1PrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.treeTm1PrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.treeTm1RatPrecRound` fitted into the range of `AzFloat` (Malachite's
`tree_t_minus_1_rational_prec_round`). -/
def treeTm1RatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.treeTm1RatPrecRound q p mode) p mode true

/-- `AzBigExpFloat.wrightOmegaPrecRound` fitted into the range of `AzFloat` (Malachite's
`wright_omega_prec_round`). -/
def wrightOmegaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.wrightOmegaPrecRound x.big p mode) p mode true

/-- `AzBigExpFloat.wrightOmegaRatPrecRound` fitted into the range of `AzFloat` (Malachite's
`wright_omega_rational_prec_round`). -/
def wrightOmegaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.wrightOmegaRatPrecRound q p mode) p mode true

/-- The polygamma function `ψ⁽ⁿ⁾(x)` (`AzBigExpFloat.polygammaLimPrecRound`) fitted into range. Near
zero `ψ⁽ⁿ⁾(x) ≈ (−1)ⁿ⁺¹ n! / xⁿ⁺¹`, so for even `n` the pole at `−0` has the opposite sign of the
pole at `+0` (the reflection), and for odd `n` both are `+∞`. -/
def polygammaPrecRound (n : Nat) (x : AzFloat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  if x.negZero && n % 2 == 0 then
    reflectNeg (fun m => fitRange (AzBigExpFloat.polygammaLimPrecRound n .zero p m) p m true) mode
  else fitRange (AzBigExpFloat.polygammaLimPrecRound n x.big p mode) p mode true

/-- The trigamma function `ψ′(x) = ψ⁽¹⁾(x)`; `ψ′(±0) = +∞`. -/
def trigammaPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  polygammaPrecRound 1 x p mode

/-- The trigamma function `ψ′(q) = ψ⁽¹⁾(q)` of a rational. -/
def trigammaRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  polygammaRatPrecRound 1 q p mode

end Azurite.AzFloat
