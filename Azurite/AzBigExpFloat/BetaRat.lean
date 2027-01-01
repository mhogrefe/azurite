/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Beta
public import Azurite.AzBigExpFloat.Equiv.BetaRatCertificate
public import Azurite.AzBigExpFloat.GammaRat
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The Beta function of two rationals

`betaRatPrecRound a b p mode` is `B(a, b)` for `AzRat`s `a`, `b`, rounded to precision `p` in
`mode` with the comparison against the exact value; `betaRat a b p` rounds to nearest.  The
bracket is that of the float function (`lnAbsBetaEncl`, `AzBigExpFloat/BetaBracket.lean`) with the
arguments entering by enclosures: the roundings of `a`, of `b` and of the exact rational
`a + b`, and for the sines the roundings of their distances to the nearest integer
(`gammaRatFrac`).

* **Special values**, as for floats: `NaN` when `a` or `b` is `0` or a negative integer;
  **`0` exactly when `a + b` is a non-positive integer** — here the sum is simply formed.
* **Exact values**: for a positive integer `b ≤ 64` (`b = 1` included) and an `a` of moderate
  size, `B(a, b)` is the rational `(b − 1)! Dᵇ / ∏ (N + j D)` for `a = N/D`, rounded by one
  division (`betaIntQuot`).
* **No fuel**, as for floats: every loop is backed by a certified one (`betaRatApprox_cert`,
  `Equiv/BetaRatCertificate.lean`), so `betaRatPrecRound` is correctly rounded at every argument
  (`betaRatPrecRound_eq`).  When `a` and `b` are not integers (`betaRatSpecial`) the value is a
  rational multiple of `π / sin (π a)` if `a + b` is an integer, and transcendental by
  Schneider's theorem otherwise; when one of them is an integer beyond the range of the exact
  values, the value is rational but has more than `p + 1` bits (`beta_int_not_mem_floatSet`).
* **At a zero argument** `betaRatPrecRound` is `NaN` (the one-sided limits `±∞` differ);
  `betaRatLimPrecRound` gives `+∞`, the limit from the right.
-/

namespace Azurite.AzBigExpFloat

/-- `B(a, n)` for a positive integer `b = n`, by one division (`betaRatIsSmallInt`). -/
def betaRatIntQuot (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  betaIntQuot (AzInt.mkNorm a.sign a.num) a.den.toAzInt b.num.toNat p mode

/-- `betaRatIntQuot` for a long `a` next to an integer, where Ziv's loop can need as many bits as `a` has
(up to `2^20` bits). -/
def betaRatLongInt? (a b : AzRat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if b.den = 1 ∧ b.sign = true ∧ b.num ≠ 0 ∧ b.num ≤ AzNat.ofNat 64 ∧ a.num.size + a.den.size ≤ 2 ^ 20
      ∧ (ratSplit? a p).isSome = true then some (betaRatIntQuot a b p mode) else none

/-- **`B(a, b)` rounded to precision `p` with `mode`, with the fuel of the Ziv loop
explicit**, and the comparison with the exact value.  The loop is backed by a certified one
(`betaRatApprox_cert`), so the result does not depend on the fuel: `betaRatLimPrecRoundFuel_eq`
(`Equiv/BetaRat.lean`). -/
def betaRatLimPrecRoundFuel (fuel : Nat) (a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hn : (betaRatPole a || betaRatPole b) = true then (nan, .eq)
  else if hz : a.num = 0 ∨ b.num = 0 then (infinity true, .eq)
  else if hp : p = 0 then (nan, .eq)
  else if h1 : betaRatIsSmallInt a b p = true then betaRatIntQuot a b p mode
  else if h2 : betaRatIsSmallInt b a p = true then betaRatIntQuot b a p mode
  else if hs : (a + b).den = 1 ∧ ((a + b).num = 0 ∨ (a + b).sign = false) then (zero, .eq)
  else
    match orTry (betaRatNear? a b p mode) fun _ =>
        orTry (betaRatLongInt? a b p mode) fun _ => betaRatLongInt? b a p mode with
    | some r => r
    | none =>
      haveI : NeZero p := ⟨hp⟩
      zivLoopBacked (betaRatApprox a b (a + b)) p mode fuel (max 64 (p + 32))
        (betaRatApprox_cert hn hz h1 h2 hs mode _ (by omega))

/-- `B(a, b)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` at a negative integer, and for `p = 0` unless the value is `+∞`):
`betaRatLimPrecRoundFuel` at the fuel `gammaFuel p`, on which the result does not depend. -/
def betaRatLimPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  betaRatLimPrecRoundFuel (gammaFuel p) a b p mode

/-- `betaRatPrecRoundFuel`: `NaN` when `a` or `b` is `0`, the pole whose one-sided limits `±∞`
differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`betaRatLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `betaRatPrecRoundFuel_zivSpec`. -/
def betaRatPrecRoundFuel (fuel : Nat) (a b : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if (a.num == 0 || b.num == 0) = true then (nan, .eq) else betaRatLimPrecRoundFuel fuel a b p mode

/-- `betaRatLimPrecRound` with `NaN` when `a` or `b` is `0` (`betaRatPrecRoundFuel` at the same
fuel); the specification is `betaRatPrecRound_eq`. -/
def betaRatPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  betaRatPrecRoundFuel (gammaFuel p) a b p mode

/-- `B(a, b)` rounded to nearest at precision `p`. -/
def betaRat (a b : AzRat) (p : Nat) : AzBigExpFloat := (betaRatPrecRound a b p .Nearest).1

end Azurite.AzBigExpFloat
