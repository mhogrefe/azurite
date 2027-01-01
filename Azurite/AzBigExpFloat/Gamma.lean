/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaBracket
public import Azurite.AzBigExpFloat.GammaNear
public import Azurite.AzBigExpFloat.Ziv
public import Azurite.AzBigExpFloat.Div
public import Azurite.AzBigExpFloat.RoundToInteger
public import Azurite.AzNat.Combinatorics.Factorial
public import Azurite.AzBigExpFloat.GammaConstants
public import Azurite.AzBigExpFloat.GammaSpecial
public import Azurite.AzBigExpFloat.Equiv.GammaCertificate

@[expose] public section

/-!
## The gamma function `Γ(x)` and its reciprocal `1/Γ(x)`

`gammaPrecRound x p mode` is `Γ(x)` (DLMF §5.2) and `reciprocalGammaPrecRound x p mode` is
`1/Γ(x)`, rounded to precision `p` in `mode`, with the comparison against the exact value;
`gamma x` and `reciprocalGamma x` round to nearest at the precision of `x`.

* **Special values of `Γ`.**  `Γ(+∞) = +∞`; `NaN` at the poles `x = 0, −1, −2, …` (at `0` the
  one-sided limits `±∞` differ, and there is no negative zero to pick one; Malachite's
  `BigExponentFloat`), at `−∞` and at `NaN`.
* **Special values of `1/Γ`.**  `1/Γ(+∞) = 0`; `1/Γ(x) = 0` exactly at `x = 0, −1, −2, …` (the
  reciprocal is entire); `NaN` at `−∞`, where it oscillates, and at `NaN`.
* **Positive integers.**  `Γ(n) = (n − 1)!` is computed exactly and rounded once when
  `n ≤ gammaIntBound p = 8p + 2048`, so the comparison is `.eq` whenever the factorial fits
  the precision; so is `1/(n − 1)!`, by one correctly rounded division.  (Beyond `p + 65` the
  odd part of `(n − 1)!` has more than `p + 1` bits, so the value is not a rounding boundary
  and the general path decides; the bound is larger because the factorial is cheaper than
  the loop up to there.)
* **Tiny arguments.**  `Γ(x) ≈ 1/x` and `1/Γ(x) ≈ x` are rounded by `gammaTiny?` and
  `reciprocalGammaTiny?` at a cost independent of the exponent.
* **Next to an integer** `k ≠ 0`, `Γ(k + d) ≈ (k − 1)!` or `±1/(n! d)`, and the reciprocals: one test
  that knows the side (`gammaNear?`, `AzBigExpFloat/GammaNear.lean`), at a cost independent of `d`.
* **Everything else.**  Ziv's loop on `gammaApprox` (`AzBigExpFloat/GammaBracket.lean`: the
  exponential of the bracket of `ln Γ`, and the reflection formula for `x < 0`), from
  `max 64 (p + 32)` bits.
* **No fuel is needed** (since 2026-12-30).  `Γ(x)` is transcendental at every rational `x`
  that is not an integer (`Azurite.irrational_gamma_rat`,
  `Theory/Transcendental/GammaRational.lean`: a vendored, kernel-checked proof), so at every
  float that is not an integer the value is no rounding boundary, the brackets converge
  (`Equiv/GammaWidth.lean`), and the loop has a termination certificate
  (`gammaApprox_cert_nonint`, `Equiv/GammaCertificate.lean`).  The loop still takes the fuel
  `gammaFuel p` first, so that the kernel can evaluate it, and is backed by the certified loop
  (`zivLoopBacked`).  The specifications `gammaPrecRound_eq` and `reciprocalGammaPrecRound_eq`
  (`Equiv/Gamma.lean`) are "correctly rounded", at every argument.
* **The quarter-integers** `x = n/4`, not integers (`gammaSpecial`): the values
  come from `√π` and the AGM constant `Γ(1/4)` with an exact rational factor
  (`gammaSpecialFast?`, `AzBigExpFloat/GammaSpecial.lean`), which is 4 to 100 times faster; the
  certified loop is the fallback (a shift beyond `gammaIntBound p`, or the fuel of the AGM
  loop running out).

There is no overflow: the exponent of an `AzBigExpFloat` is unbounded.  The cost grows with the size
of the result — `Γ(x)` for `x ≈ 2^k` needs `ln Γ(x)` to `k + lg k` bits beyond the precision.
-/

namespace Azurite.AzBigExpFloat

/-- Is `x = 1/4`? -/
def isQuarter (x : AzBigExpFloat) : Bool :=
  le x (one <<< AzInt.ofInt (-2)) && le (one <<< AzInt.ofInt (-2)) x

/-- **`Γ(x)` with the fuel of its Ziv loop as an argument**: `Γ(x)` rounded to precision `p`
with `mode`, and the comparison with the exact value (`(nan, .eq)` at the poles and for
`p = 0` unless the value is `+∞`).  `gammaPrecRound` is this function at the fuel
`gammaFuel p`; the result does not depend on the fuel (`gammaPrecRoundFuel_eq`,
`Equiv/Gamma.lean`).

* **Positive integers**: the exact factorial up to `gammaIntBound p`; beyond it `(n − 1)!` is
  no rounding boundary (its odd part has more than `p + 1` bits), so the loop is a certified
  one (`gammaApprox_cert_int`).
* **The quarter-integers** (`gammaSpecial`: `x = n/4`, not an integer) go through the
  constants `√π` and `Γ(1/4)` (`gammaSpecialFast?`, `AzBigExpFloat/GammaSpecial.lean`).  There
  `Γ(x)` is irrational by Chudnovsky's theorem, so behind the constants stands a certified
  loop (`gammaApprox_cert`).
* **Everything else**: the loop with fuel, backed by the certified loop (`zivLoopBacked`,
  `gammaApprox_cert_nonint`): `Γ(x)` is irrational at every float that is not an integer. -/
def gammaPrecRoundFuel (fuel : Nat) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity s => if s then (infinity true, .eq) else (nan, .eq)
  | zero => (nan, .eq)
  | finite s e q m hv =>
    if hpole : (isInteger (finite s e q m hv) && !s) = true then (nan, .eq)
    else if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      match orTry (gammaTiny? (finite s e q m hv) e q p mode)
          fun _ => gammaNear? false (finite s e q m hv) p mode with
      | some r => r
      | none =>
        if hsm : gammaSmallInt (finite s e q m hv) (gammaIntBound p) = true then
          setPrecRound (ofAzNat (AzNat.factorial
            ((truncToAzInt (finite s e q m hv)).abs.toNat - 1))) p mode
        else if hc : gammaSpecial (finite s e q m hv) = true then
          match gammaSpecialFast? false s
              (truncToAzInt (finite s e q m hv <<< AzInt.ofInt 2)).abs 4 p mode with
          | some r =>
            nanOrElse r fun _ =>
              zivLoopCertified (gammaApprox false (finite s e q m hv) e s) p mode
                (max 64 (p + 32)) (gammaApprox_cert false hv hc p mode _ (by omega))
          | none =>
            zivLoopCertified (gammaApprox false (finite s e q m hv) e s) p mode
              (max 64 (p + 32)) (gammaApprox_cert false hv hc p mode _ (by omega))
        else if hI : isInteger (finite s e q m hv) = true then
          zivLoopCertified (gammaApprox false (finite s e q m hv) e s) p mode
            (max 64 (p + 32)) (gammaApprox_cert_int hv p hpole hsm hI mode _ (by omega))
        else
          zivLoopBacked (gammaApprox false (finite s e q m hv) e s) p mode fuel (max 64 (p + 32))
            (gammaApprox_cert_nonint false hv hI p mode _ (by omega))

/-- `Γ(x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` at the poles and for `p = 0` unless the value is `+∞`): `gammaPrecRoundFuel` at
the fuel `gammaFuel p`.  The result is always the correctly rounded value
(`gammaPrecRound_eq`). -/
def gammaPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  gammaPrecRoundFuel (gammaFuel p) x p mode

/-- `Γ(x)` rounded to nearest at the precision of `x`. -/
def gamma (x : AzBigExpFloat) : AzBigExpFloat := (gammaPrecRound x (x.precision?.getD 1) .Nearest).1

/-- **`1/Γ(x)` with the fuel of its Ziv loop as an argument**: `1/Γ(x)` rounded to precision
`p` with `mode`, and the comparison with the exact value (`(nan, .eq)` for `p = 0` unless the
value is `0`).  The branches are those of `gammaPrecRoundFuel`; at a positive integer beyond
`gammaIntBound p` the value `1/(n − 1)!` is not dyadic, so the loop is a certified one
(`gammaApprox_cert_int_recip`).  The result does not depend on the fuel
(`reciprocalGammaPrecRoundFuel_eq`, `Equiv/Gamma.lean`). -/
def reciprocalGammaPrecRoundFuel (fuel : Nat) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity s => if s then (zero, .eq) else (nan, .eq)
  | zero => (zero, .eq)
  | finite s e q m hv =>
    if hpole : (isInteger (finite s e q m hv) && !s) = true then (zero, .eq)
    else if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      match orTry (reciprocalGammaTiny? (finite s e q m hv) e q p mode)
          fun _ => gammaNear? true (finite s e q m hv) p mode with
      | some r => r
      | none =>
        if hsm : gammaSmallInt (finite s e q m hv) (gammaIntBound p) = true then
          divPrecRound one (ofAzNat (AzNat.factorial
            ((truncToAzInt (finite s e q m hv)).abs.toNat - 1))) p mode
        else if hc : gammaSpecial (finite s e q m hv) = true then
          match gammaSpecialFast? true s
              (truncToAzInt (finite s e q m hv <<< AzInt.ofInt 2)).abs 4 p mode with
          | some r =>
            nanOrElse r fun _ =>
              zivLoopCertified (gammaApprox true (finite s e q m hv) e s) p mode
                (max 64 (p + 32)) (gammaApprox_cert true hv hc p mode _ (by omega))
          | none =>
            zivLoopCertified (gammaApprox true (finite s e q m hv) e s) p mode
              (max 64 (p + 32)) (gammaApprox_cert true hv hc p mode _ (by omega))
        else if hI : isInteger (finite s e q m hv) = true then
          zivLoopCertified (gammaApprox true (finite s e q m hv) e s) p mode
            (max 64 (p + 32)) (gammaApprox_cert_int_recip hv p hpole hsm hI mode _ (by omega))
        else
          zivLoopBacked (gammaApprox true (finite s e q m hv) e s) p mode fuel (max 64 (p + 32))
            (gammaApprox_cert_nonint true hv hI p mode _ (by omega))

/-- `1/Γ(x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` unless the value is `0`): `reciprocalGammaPrecRoundFuel` at the fuel
`gammaFuel p`.  The result is always the correctly rounded value
(`reciprocalGammaPrecRound_eq`). -/
def reciprocalGammaPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  reciprocalGammaPrecRoundFuel (gammaFuel p) x p mode

/-- `1/Γ(x)` rounded to nearest at the precision of `x`. -/
def reciprocalGamma (x : AzBigExpFloat) : AzBigExpFloat :=
  (reciprocalGammaPrecRound x (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
