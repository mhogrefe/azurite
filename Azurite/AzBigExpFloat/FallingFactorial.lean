/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PochhammerRat
public import Azurite.AzRat.Unary

@[expose] public section

/-!
## The falling factorial `x (x − 1) ⋯ (x − n + 1)`

`fallingFactorialPrecRound x n p mode` is the falling factorial of a float `x` and a natural
number `n`, rounded to precision `p` in `mode`, with the comparison against the exact value;
`fallingFactorial x n` rounds to nearest at the precision of `x`.
`fallingFactorialRatPrecRound q n p mode` and `fallingFactorialRat q n p` take an `AzRat`.

* It is Pochhammer's symbol reflected: `x (x − 1) ⋯ (x − n + 1) = (−1)ⁿ (−x)ₙ`.  For an even
  `n` the functions are `pochhammerPrecRound` / `pochhammerRatPrecRound` at `−x`; for an odd
  `n`, the negation of their result in the opposite rounding mode.  Everything is inherited:
  the exact zero when a factor vanishes (`x` an integer with `0 ≤ x < n`), the exact path
  for cheap products, the loop at a cost independent of `n`.
* **Special values**: `1` for `n = 0` at every `x` but `NaN`; for `n ≥ 1`, `+∞` at `+∞` and
  `(−1)ⁿ ∞` at `−∞`.
* **Contract** (`Equiv/FallingFactorial.lean`): `fallingFactorialPrecRound_eq_or`,
  `fallingFactorialRatPrecRound_eq_or` — correctly rounded, or `(nan, .eq)` when the fuel
  runs out.
-/

namespace Azurite.AzBigExpFloat

/-- The result `r` of rounding `v` in the mode `−mode`, as the result of rounding `−v` in
`mode`. -/
def negRounded (r : AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering := (-r.1, r.2.swap)

/-- The falling factorial of a finite `x` (zero included) for `n ≥ 1`, with the fuel of the
Ziv loop explicit. -/
def fallingRealFuel (fuel : Nat) (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if n % 2 = 0 then pochRealFuel fuel (-x) n p mode
  else negRounded (pochRealFuel fuel (-x) n p (-mode))

/-- `x (x − 1) ⋯ (x − n + 1)` rounded to precision `p` with `mode`, and the comparison with
the exact value (`(nan, .eq)` for `p = 0` unless the value is `0` or infinite, or if the fuel
runs out), with the fuel of the Ziv loop explicit. -/
def fallingFactorialPrecRoundFuel (fuel : Nat) (x : AzBigExpFloat) (n p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | x =>
    if n = 0 then (if p = 0 then (nan, .eq) else setPrecRound one p mode)
    else
      match x with
      | infinity s => (infinity (s || n % 2 == 0), .eq)
      | x => fallingRealFuel fuel x n p mode

/-- `x (x − 1) ⋯ (x − n + 1)` rounded to precision `p` with `mode`, and the comparison with
the exact value: `fallingFactorialPrecRoundFuel` at the fuel `gammaFuel p`.  The
specification is `fallingFactorialPrecRoundFuel_zivSpec` (`Equiv/FallingFactorial.lean`). -/
def fallingFactorialPrecRound (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  fallingFactorialPrecRoundFuel (gammaFuel p) x n p mode

/-- The falling factorial rounded to nearest at the precision of `x`. -/
def fallingFactorial (x : AzBigExpFloat) (n : Nat) : AzBigExpFloat :=
  (fallingFactorialPrecRound x n (x.precision?.getD 1) .Nearest).1

/-- `q (q − 1) ⋯ (q − n + 1)` for a rational `q`, rounded to precision `p` with `mode`, and
the comparison with the exact value (`(nan, .eq)` for `p = 0` unless the value is `0`, or if
the fuel runs out), with the fuel of the Ziv loop explicit. -/
def fallingFactorialRatPrecRoundFuel (fuel : Nat) (q : AzRat) (n p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if n % 2 = 0 then pochhammerRatPrecRoundFuel fuel (-q) n p mode
  else negRounded (pochhammerRatPrecRoundFuel fuel (-q) n p (-mode))

/-- `q (q − 1) ⋯ (q − n + 1)` rounded to precision `p` with `mode`, and the comparison with
the exact value: `fallingFactorialRatPrecRoundFuel` at the fuel `gammaFuel p`.  The
specification is `fallingFactorialRatPrecRoundFuel_zivSpec`
(`Equiv/FallingFactorial.lean`). -/
def fallingFactorialRatPrecRound (q : AzRat) (n p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  fallingFactorialRatPrecRoundFuel (gammaFuel p) q n p mode

/-- The falling factorial of a rational, rounded to nearest at precision `p`. -/
def fallingFactorialRat (q : AzRat) (n p : Nat) : AzBigExpFloat :=
  (fallingFactorialRatPrecRound q n p .Nearest).1

end Azurite.AzBigExpFloat
