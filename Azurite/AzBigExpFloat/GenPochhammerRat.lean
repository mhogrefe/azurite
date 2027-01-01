/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PochhammerRat
public import Azurite.AzBigExpFloat.GenPochhammer
public import Azurite.AzBigExpFloat.BetaRat
public import Azurite.AzBigExpFloat.Equiv.GenPochhammerRatCertificate

@[expose] public section

/-!
## The generalized Pochhammer symbol of two rationals

`genPochhammerRatPrecRound x y p mode` is `Γ(x + y)/Γ(x)` for `AzRat`s `x`, `y`, rounded to
precision `p` in `mode` with the comparison against the exact value; `genPochhammerRat x y p`
rounds to nearest.  The cases are those of the float function (`AzBigExpFloat/GenPochhammer.lean`):

* **an integer `y ≥ 0`**: `pochhammerRatPrecRound x y`;
* **an integer `y < 0`**, `n = −y`: `1/((x − 1) ⋯ (x − n))` — `NaN` at `x = 1, …, n`
  (`genPochRatPole`), the exact quotient for a short `x` and a cheap product, otherwise the
  reciprocal of the enclosure of `(x − n)ₙ` (`recipPochCoreOf`) at the roundings of the exact
  rational `x − n`;
* **two denominators that are powers of two**: `x` and `y` are floats, and the function for floats
  answers (`genPochRealFuel`);
* **otherwise**: `0` at `x = 0, −1, …`; `NaN` at `x + y = 0, −1, …` — the sum is simply
  formed —; elsewhere Ziv's loop on `gammaQuotEnclOf` at the roundings of `x` and
  of `x + y`.

**No fuel for an integer `y`**: when the denominator of `x` is a power of two the function for
floats answers; when it is not, the exact quotient stands behind the loop, and takes over once it
is the cheaper one (`pochLoopFuel`).  **No fuel where `x` or `x + y` is an integer** (`genPochRatKnown`): the
value is irrational.  Elsewhere nothing is known about the value, and the loop keeps its fuel.

**Contract** (`Equiv/GenPochhammerRat.lean`): `genPochhammerRatPrecRound_eq_of_int`,
`genPochhammerRatPrecRound_eq_or`.
-/

namespace Azurite.AzBigExpFloat

/-- `Γ(x − n)/Γ(x) = 1 / ((x − 1) ⋯ (x − n))` for a rational `x`, with the fuel of the Ziv
loop explicit; the result does not depend on it (`genPochRatNegIntFuel_eq`). -/
def genPochRatNegIntFuel (fuel : Nat) (x : AzRat) (n p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if genPochRatPole x n then (nan, .eq)
  else if p = 0 then (nan, .eq)
  else if (n ≤ 128 ∧ x.num.size + x.den.size ≤ 2 * p + 1024)
      ∨ pochExactCheap (x.num.size + x.den.size) n p = true then
    recipPochIntQuot (AzInt.mkNorm x.sign x.num) x.den.toAzInt n p mode
  else if pochRatSpecial x = true then
    nanOrElse (zivLoop (recipPochRatApprox (x - (n : AzRat)) n) p mode
        (pochLoopFuel (x.num.size + x.den.size) n fuel (max 64 (p + 32))) (max 64 (p + 32)))
      fun _ => recipPochIntQuot (AzInt.mkNorm x.sign x.num) x.den.toAzInt n p mode
  else genPochNegIntFuel fuel (dyadicFloat x) n p mode

/-- `Γ(x + y)/Γ(x)` rounded to precision `p` with `mode`, and the comparison with the exact
value (`(nan, .eq)` at a pole, for `p = 0` unless the value is `0`, or if the fuel runs
out), with the fuel of the Ziv loops explicit. -/
def genPochhammerRatPrecRoundFuel (fuel : Nat) (x y : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if y.den = 1 then
    if y.sign = true ∨ y.num = 0 then pochhammerRatPrecRoundFuel fuel x y.num.toNat p mode
    else genPochRatNegIntFuel fuel x y.num.toNat p mode
  else if !pochRatSpecial x && !pochRatSpecial y then
    genPochRealFuel fuel (dyadicFloat x) (dyadicFloat y) p mode
  else if isNonposIntRat x then (zero, .eq)
  else if isNonposIntRat (x + y) then (nan, .eq)
  else if hp : p = 0 then (nan, .eq)
  else if h : genPochRatKnown x y (x + y) = true then
    haveI : NeZero p := ⟨hp⟩
    zivLoopBacked (genPochRatApprox x (x + y)) p mode fuel (max 64 (p + 32))
      (genPochRatApprox_cert h p mode _ (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 64 _)))
  else zivLoop (genPochRatApprox x (x + y)) p mode fuel (max 64 (p + 32))

/-- `Γ(x + y)/Γ(x)` rounded to precision `p` with `mode`, and the comparison with the exact
value: `genPochhammerRatPrecRoundFuel` at the fuel `gammaFuel p`.  The specification is
`genPochhammerRatPrecRoundFuel_zivSpec` (`Equiv/GenPochhammerRat.lean`). -/
def genPochhammerRatPrecRound (x y : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  genPochhammerRatPrecRoundFuel (gammaFuel p) x y p mode

/-- `Γ(x + y)/Γ(x)` rounded to nearest at precision `p`. -/
def genPochhammerRat (x y : AzRat) (p : Nat) : AzBigExpFloat :=
  (genPochhammerRatPrecRound x y p .Nearest).1

end Azurite.AzBigExpFloat
