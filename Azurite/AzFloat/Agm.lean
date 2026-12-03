/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.AgmBracket
public import Azurite.AzFloat.Equiv.AgmCertificate

@[expose] public section

/-!
## The arithmetic–geometric mean

`agmPrecRound x y p mode` is `AGM(x, y)` correctly rounded to precision `p` in `mode`, with the
comparison against the exact value (MCA §4.8); `agmRatPrecRound` takes two `AzRat`s and
`agmFloatRatPrecRound` an `AzFloat` and an `AzRat`.  The bracket — an interval iteration of
`(a, b) ↦ ((a + b)/2, √(ab))` — is in `AzFloat/AgmBracket.lean`.

Special values: `NaN` or a negative argument gives `NaN`; a zero argument gives `0` unless the
other is `+∞` (`NaN`); `+∞` with a positive argument gives `+∞`; `AGM(x, x) = x` is returned
exactly (rounded to `p`) — this case cannot be left to the loop, since `x` may be a rounding
boundary.

Termination: for distinct positive rational `x, y` (the values of floats and of `AzRat`s) the
value `AGM(x, y)` is irrational (`Azurite.Schneider.irrational_AGM`, the rational case of
Schneider's theorem on the periods of elliptic curves), so it is no rounding boundary, and the
Ziv loop has a termination certificate (`agmApprox_cert`, `Equiv/AgmCertificate.lean`).  The
loop is `zivLoopBacked`: `agmFuel p` doublings of the working precision by the structurally
recursive loop, then the certified loop.  No fuel is involved in the results, and the
specifications are "correctly rounded" (`agmPrecRound_eq_liftVal₂`,
`agmRatPrecRound_eq_liftVal₀`, `agmFloatRatPrecRound_eq_roundVal`, `Equiv/Agm.lean`).
-/

namespace Azurite.AzFloat

/-- `AGM(x, y)` rounded to precision `p` with `mode`, and the comparison with the exact
value. -/
def agmPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if h1 : (x.isNaN || y.isNaN) = true then (nan, .eq)
  else if h2 : (x.isNegative || y.isNegative) = true then (nan, .eq)
  else if h3 : (x.isZero || y.isZero) = true then
    (if x.isInfinite || y.isInfinite then (nan, .eq) else (zero, .eq))
  else if h4 : (x.isInfinite || y.isInfinite) = true then (infinity true, .eq)
  else if h5 : eqIEEE x y = true then setPrecRound x p mode
  else if hp : p = 0 then zivLoop (agmApprox x y) p mode (agmFuel p) (p + zivGuardBits)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopBacked (agmApprox x y) p mode (agmFuel p) (p + zivGuardBits)
      (agmApprox_cert h1 h2 h3 h4 h5 p mode _ (by unfold zivGuardBits; omega))

/-- `AGM(x, y)` rounded to nearest at precision `p`. -/
def agm (x y : AzFloat) (p : Nat) : AzFloat := (agmPrecRound x y p .Nearest).1

/-- `AGM(q₁, q₂)` of two rationals, rounded to precision `p` with `mode` (`NaN` for a negative
argument; `0` for a zero one; `q` itself for `q₁ = q₂`). -/
def agmRatPrecRound (q₁ q₂ : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if h1 : q₁ < 0 ∨ q₂ < 0 then (nan, .eq)
  else if h2 : q₁ = 0 ∨ q₂ = 0 then (zero, .eq)
  else if h3 : q₁ = q₂ then ofAzRatRound q₁ p mode
  else if hp : p = 0 then zivLoop (agmRatApprox q₁ q₂) p mode (agmFuel p) (p + zivGuardBits)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopBacked (agmRatApprox q₁ q₂) p mode (agmFuel p) (p + zivGuardBits)
      (agmRatApprox_cert h1 h2 h3 p mode _ (by unfold zivGuardBits; omega))

/-- `AGM(q₁, q₂)` rounded to nearest. -/
def agmRat (q₁ q₂ : AzRat) (p : Nat) : AzFloat := (agmRatPrecRound q₁ q₂ p .Nearest).1

/-- `AGM(x, q)` of a float and a rational, rounded to precision `p` with `mode`.  The
exact-equality case `x = q` (where the loop could not terminate) is detected by the correctly
rounded `x − q` at one bit, which is zero iff `x = q`, without materializing `x` as a
rational. -/
def agmFloatRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  if h1 : x.isNaN = true then (nan, .eq)
  else if h2 : x.isNegative = true ∨ q < 0 then (nan, .eq)
  else if h3 : q = 0 then (if x.isInfinite then (nan, .eq) else (zero, .eq))
  else if h4 : x.isZero = true then (zero, .eq)
  else if h5 : x.isInfinite = true then (infinity true, .eq)
  else if h6 : (subRatPrecRound x q 1 .Floor).1.isZero = true then setPrecRound x p mode
  else if hp : p = 0 then
    zivLoop (agmFloatRatApprox x q) p mode (agmFuel p) (p + zivGuardBits)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopBacked (agmFloatRatApprox x q) p mode (agmFuel p) (p + zivGuardBits)
      (agmFloatRatApprox_cert h1 h2 h3 h4 h5 h6 p mode _ (by unfold zivGuardBits; omega))

/-- `AGM(x, q)` rounded to nearest. -/
def agmFloatRat (x : AzFloat) (q : AzRat) (p : Nat) : AzFloat :=
  (agmFloatRatPrecRound x q p .Nearest).1

end Azurite.AzFloat
