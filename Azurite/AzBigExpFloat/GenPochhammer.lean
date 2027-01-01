/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GenPochhammerNear
public import Azurite.AzBigExpFloat.Equiv.GenPochhammerCertificate
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The generalized Pochhammer symbol `(x)_y = Γ(x + y) / Γ(x)`

`genPochhammerPrecRound x y p mode` is `Γ(x + y)/Γ(x)` for floats `x`, `y`, rounded to
precision `p` in `mode`, with the comparison against the exact value; `genPochhammer x y`
rounds to nearest at the larger of the precisions of `x` and `y`.

* **An integer `y ≥ 0`**: Pochhammer's symbol `(x)ₙ`, `n = y` (`pochRealFuel`) — a polynomial in
  `x`, also where `Γ(x)` has a pole (the limit of the quotient).
* **An integer `y < 0`**, `n = −y`: `1 / ((x − 1)(x − 2) ⋯ (x − n))`, again the limit at the
  poles of `Γ(x)`; a pole of its own, `NaN`, at `x = 1, …, n` (`genPochPole`).  An exact
  quotient of integers where that is cheap (`recipPochExact?`), otherwise the reciprocal of
  the enclosure of the product (`recipPochCore`, on `pochCoreOf`), and the exact quotient
  (`recipPochExactAll`) once it is the cheaper one (`pochLoopFuel`): no fuel is needed.
* **Otherwise** (`y` not an integer): `0` at the poles `x = 0, −1, −2, …` of `Γ(x)`; `NaN` at
  the poles `x + y = 0, −1, −2, …` of `Γ(x + y)`; elsewhere Ziv's loop on
  `genPochCore`: the exponential of

    `ln |Γ(x + y)| − ln |Γ(x)| = t_s − t_x + ½ ln (q_s / q_x)`

  from two pieces of `ln |Γ|` (`lnGammaPiece`, `AzBigExpFloat/BetaBracket.lean`: Stirling's series,
  with the reflection formula for a negative argument), sharing the table of tangent
  numbers, `π` and one logarithm.
  Where `x` or `x + y` is an integer the value is irrational (`genPochKnown`), and the loop is backed
  by the certified one; elsewhere it has fuel.
* **Huge and tiny arguments** (`pochNear?`, `genPochNear?`): where the value is extremely close to
  `x^y`, to `1` or to `x/(x + y)`, one rounding test that knows the side answers.
* **Infinite arguments**: `NaN`.
* **Contract** (`Equiv/GenPochhammer.lean`): `genPochhammerPrecRound_eq_of_known` — correctly rounded
  for an integer `y` and where `genPochKnown` holds — and `genPochhammerPrecRound_eq_or` — correctly
  rounded, or `(nan, .eq)` when the fuel runs out.

The cost of the loop grows with the size of `ln Γ` at the arguments: where `|y|` is between about
`√x` and `x` the two logarithms cancel, and the working precision pays for it.
-/

namespace Azurite.AzBigExpFloat

/-! ### A negative integer `y = −n` -/

/-- `Γ(x − n)/Γ(x) = 1 / ((x − 1) ⋯ (x − n))` for a finite `x` and `n ≥ 1`, with the fuel of the
Ziv loop explicit; the result does not depend on it (`genPochNegIntFuel_eq`). -/
def genPochNegIntFuel (fuel : Nat) (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if genPochPole x n then (nan, .eq)
  else if p = 0 then (nan, .eq)
  else
    match recipPochExact? x n p mode with
    | some r => r
    | none =>
      match pochNear? true x n p mode with
      | some r => r
      | none =>
        nanOrElse (zivLoop (fun w => gammaApproxOf (recipPochCore x n w) w) p mode
          (pochLoopFuel (pochFloatBits x) n fuel (max 64 (p + 32))) (max 64 (p + 32))) fun _ => recipPochExactAll x n p mode

/-! ### The driver -/

/-- `Γ(x + y)/Γ(x)` for finite `x`, `y` (zero included), with the fuel of the Ziv loops
explicit. -/
def genPochRealFuel (fuel : Nat) (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if isInteger y then
    if le zero y then pochRealFuel fuel x (truncToAzInt y).abs.toNat p mode
    else genPochNegIntFuel fuel x (truncToAzInt y).abs.toNat p mode
  else if isInteger x && le x zero then (zero, .eq)
  else if sumIsNonposInt x y then (nan, .eq)
  else if hp : p = 0 then (nan, .eq)
  else
    match genPochNear? x y p mode with
    | some r => r
    | none =>
      if h : genPochKnown x y = true then
        haveI : NeZero p := ⟨hp⟩
        zivLoopBacked (genPochApprox x y) p mode fuel (max 64 (p + 32))
          (genPochApprox_cert h p mode _ (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 64 _)))
      else zivLoop (genPochApprox x y) p mode fuel (max 64 (p + 32))

/-- `Γ(x + y)/Γ(x)` rounded to precision `p` with `mode`, and the comparison with the exact
value (`(nan, .eq)` at a pole, for an infinite argument, for `p = 0` unless the value is `0`,
or if the fuel runs out), with the fuel of the Ziv loops explicit. -/
def genPochhammerPrecRoundFuel (fuel : Nat) (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x, y with
  | nan, _ => (nan, .eq)
  | _, nan => (nan, .eq)
  | infinity _, _ => (nan, .eq)
  | _, infinity _ => (nan, .eq)
  | x, y => genPochRealFuel fuel x y p mode

/-- `Γ(x + y)/Γ(x)` rounded to precision `p` with `mode`, and the comparison with the exact
value: `genPochhammerPrecRoundFuel` at the fuel `gammaFuel p`.  The specification is
`genPochhammerPrecRoundFuel_zivSpec` (`Equiv/GenPochhammer.lean`). -/
def genPochhammerPrecRound (x y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  genPochhammerPrecRoundFuel (gammaFuel p) x y p mode

/-- `Γ(x + y)/Γ(x)` rounded to nearest at the larger of the precisions of `x` and `y`. -/
def genPochhammer (x y : AzBigExpFloat) : AzBigExpFloat :=
  (genPochhammerPrecRound x y (max (x.precision?.getD 1) (y.precision?.getD 1)) .Nearest).1

end Azurite.AzBigExpFloat
