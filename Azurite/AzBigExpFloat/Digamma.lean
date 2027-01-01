/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.DigammaBracket
public import Azurite.AzBigExpFloat.GammaNear
public import Azurite.AzBigExpFloat.LnGamma

@[expose] public section

/-!
## The digamma function `ψ(x) = Γ′(x)/Γ(x)`

`digammaPrecRound x p mode` is `ψ(x)` (DLMF §5.2(i)) rounded to precision `p` in `mode`, with
the comparison against the exact value; `digamma x` rounds to nearest at the precision of `x`.

* **Special values.**  `ψ(+∞) = +∞`; `NaN` at the poles `0, −1, −2, …`, at `−∞` and at `NaN`.
* **Rounding.**  A tiny argument goes through `digammaTiny?`, one next to another pole through
  `digammaNear?` (`AzBigExpFloat/GammaNear.lean`: `ψ(d − n) ≈ −1/d`, on a known side); otherwise Ziv's loop on
  `digammaEncl` (`AzBigExpFloat/DigammaBracket.lean`): the shifted asymptotic series for `x > 0`,
  the reflection formula for `x < 0`.
* **Fuel.**  The loop has fuel (`lnGammaFuel p`, the common `zivDefaultFuel`): a termination
  certificate would need `ψ(x)` to be irrational at the float `x`, which is not known even
  for `ψ(1) = −γ`.
  The specification `digammaPrecRound_eq_or` (`Equiv/Digamma.lean`) is "correctly rounded, or
  `NaN`".  The zeros of `ψ` (`1.4616…` and one between any two consecutive poles) are not
  floats as far as anyone knows; next to one the loop doubles its precision until the value
  separates from `0`.
* **At `0`**, with no negative zero to pick a side, `digammaPrecRound` is `NaN` (the one-sided
  limits `∓∞` differ; Malachite's `BigExponentFloat` rule); `digammaLimPrecRound` gives `−∞`,
  the limit from the right, which `AzFloat` uses at `+0`.
-/

namespace Azurite.AzBigExpFloat

/-- The bracket of `ψ(x)` as a pair of `Roundable`s, the lower end strictly below the value;
the dummy bracket `[−1, 1]` when there is no enclosure at this level. -/
def digammaApprox (x : AzBigExpFloat) (e : AzInt) (pos : Bool) (w : Nat) : Roundable × Roundable :=
  lnAbsGammaApproxOf (digammaEncl x e pos w) w

/-- The first working precision of the loop for an argument below `2^e`: `p + 32`, and `|e|`
more for a tiny argument whose one-test path failed. -/
def digammaStart (e : AzInt) (p : Nat) : Nat :=
  max 64 (p + 32
    + (if e.sign = false ∧ p + zivGuardBits + 8 ≤ e.abs.toNat then e.abs.toNat else 0))

/-- `ψ(x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` at the negative integers, for `p = 0` unless the value is infinite, or if the
fuel runs out), with the fuel of the Ziv loop explicit. -/
def digammaLimPrecRoundFuel (fuel : Nat) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity s => if s then (infinity true, .eq) else (nan, .eq)
  | zero => (infinity false, .eq)
  | finite s e q m hv =>
    if !s && isInteger (finite s e q m hv) then (nan, .eq)
    else if p = 0 then (nan, .eq)
    else
      match orTry (digammaTiny? (finite s e q m hv) e q p mode)
          fun _ => digammaNear? (finite s e q m hv) p mode with
      | some r => r
      | none =>
        zivLoop (digammaApprox (finite s e q m hv) e s) p mode fuel (digammaStart e p)

/-- `ψ(x)` rounded to precision `p` with `mode`, and the comparison with the exact value:
`digammaLimPrecRoundFuel` at the fuel `lnGammaFuel p`.  The specification is
`digammaLimPrecRoundFuel_zivSpec` (`Equiv/Digamma.lean`). -/
def digammaLimPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  digammaLimPrecRoundFuel (lnGammaFuel p) x p mode

/-- `digammaPrecRoundFuel`: `NaN` at `x = 0`, the pole whose one-sided limits `±∞`
differ (Malachite's `BigExponentFloat` rule: there is no negative zero to pick one);
`digammaLimPrecRoundFuel` elsewhere, which gives the limit from the right there (the value
`AzFloat` uses at `+0`).  The specification is `digammaPrecRoundFuel_zivSpec`. -/
def digammaPrecRoundFuel (fuel : Nat) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if x.isZero = true then (nan, .eq) else digammaLimPrecRoundFuel fuel x p mode

/-- `digammaLimPrecRound` with `NaN` at `x = 0` (`digammaPrecRoundFuel` at the same fuel);
the specification is `digammaPrecRound_eq_or`. -/
def digammaPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  digammaPrecRoundFuel (lnGammaFuel p) x p mode

/-- `ψ(x)` rounded to nearest at the precision of `x`. -/
def digamma (x : AzBigExpFloat) : AzBigExpFloat := (digammaPrecRound x (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
