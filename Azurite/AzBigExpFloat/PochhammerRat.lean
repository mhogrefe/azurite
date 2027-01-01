/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PochhammerRatBracket

@[expose] public section

/-!
## Pochhammer's symbol of a rational

`pochhammerRatPrecRound q n p mode` is `(q)ₙ = q (q + 1) ⋯ (q + n − 1)` for an `AzRat` `q` and a
natural number `n`, rounded to precision `p` in `mode` with the comparison against the exact
value; `pochhammerRat q n p` rounds to nearest.  The value is a rational number.

* **Special values**: `(q)₀ = 1`; `0` exactly when a factor vanishes — `q` an integer with
  `−n < q ≤ 0` (`pochRatHasZero`).
* **Exact path** (`pochRatExact?`): for `n ≤ 128` and a `q = N/D` whose numerator and
  denominator have at most `2p + 1024` bits together, or whenever the product is cheaper
  than the loop (`pochExactCheap`), `∏ (N + j D) / Dⁿ` by one correctly rounded division of
  exact floats (`pochIntQuot`).
* **Otherwise** Ziv's loop on `pochCoreOf` (`AzBigExpFloat/Pochhammer.lean`) at the roundings of
  `q`, split at the number `pochRatSplit q n` of negative factors
  (`AzBigExpFloat/PochhammerRatBracket.lean`).
* **No fuel**: behind the loop stands the exact product, which takes over once it is the cheaper
  one (`pochLoopFuel`).  With a power of two for a denominator (not `pochRatSpecial`) `q` is a
  float, and the function for floats answers (`pochRealFuel`), which needs no fuel either.
* **Contract**: `pochhammerRatPrecRound_eq` (`Equiv/PochhammerRat.lean`) — correctly rounded.
-/

namespace Azurite.AzBigExpFloat

/-- `(q)ₙ` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` unless the value is `0`), with the fuel of the Ziv loop explicit. -/
def pochhammerRatPrecRoundFuel (fuel : Nat) (q : AzRat) (n p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if n = 0 then (if p = 0 then (nan, .eq) else setPrecRound one p mode)
  else if pochRatHasZero q n then (zero, .eq)
  else if p = 0 then (nan, .eq)
  else
    match pochRatExact? q n p mode with
    | some r => r
    | none =>
      if pochRatSpecial q = true then
        nanOrElse (zivLoop (pochRatApprox q n) p mode
            (pochLoopFuel (q.num.size + q.den.size) n fuel (max 64 (p + 32))) (max 64 (p + 32)))
          fun _ => pochIntQuot (AzInt.mkNorm q.sign q.num) q.den.toAzInt n p mode
      else pochRealFuel fuel (dyadicFloat q) n p mode

/-- `(q)ₙ` rounded to precision `p` with `mode`, and the comparison with the exact value:
`pochhammerRatPrecRoundFuel` at the fuel `gammaFuel p`.  The specification is
`pochhammerRatPrecRoundFuel_zivSpec` (`Equiv/PochhammerRat.lean`). -/
def pochhammerRatPrecRound (q : AzRat) (n p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  pochhammerRatPrecRoundFuel (gammaFuel p) q n p mode

/-- `(q)ₙ` rounded to nearest at precision `p`. -/
def pochhammerRat (q : AzRat) (n p : Nat) : AzBigExpFloat := (pochhammerRatPrecRound q n p .Nearest).1

end Azurite.AzBigExpFloat
