/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Arith
public import Azurite.AzBigExpFloat.Compound
public import Azurite.AzBigExpFloat.CompoundRat

@[expose] public section

/-!
# The compound function on `AzFloat`

`(1 + x)^n` (Malachite's `compound_prec_round`): the `AzBigExpFloat` result followed by
`fitRange`. The result is never negative, and a zero result is `+0`. `compoundRatPrecRound` is
the same for a rational `q` (`(1 + q)^n`, through `AzBigExpFloat.compoundRatPrecRound`).
-/

namespace Azurite.AzFloat

/-- `(1 + x)^n` rounded to precision `p` with `mode`, with the comparison of the result against
the exact value. -/
def compoundPrecRound (x : AzFloat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  fitRange (AzBigExpFloat.compoundPrecRound x.big n p mode) p mode true

/-- `(1 + x)^n` at the precision of `x`, rounded to nearest. -/
def compound (x : AzFloat) (n : AzInt) : AzFloat :=
  (compoundPrecRound x n (x.precision?.getD 1) .Nearest).1

/-- `(1 + q)^n` for a rational `q`, rounded to precision `p` with `mode`, with the comparison of
the result against the exact value. -/
def compoundRatPrecRound (q : AzRat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  fitRange (AzBigExpFloat.compoundRatPrecRound q n p mode) p mode true

/-- `(1 + q)^n` for a rational `q` at precision `p`, rounded to nearest. -/
def compoundRat (q : AzRat) (n : AzInt) (p : Nat) : AzFloat :=
  (compoundRatPrecRound q n p .Nearest).1

end Azurite.AzFloat
