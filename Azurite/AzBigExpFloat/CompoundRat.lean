/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.RatPow
public import Azurite.AzRat.Add

@[expose] public section

/-!
# The compound function `(1 + q)^n` of a rational

`compoundRatPrecRound q n p mode` is `(1 + q)^n` for an `AzRat` `q` and an integer `n`, correctly
rounded to precision `p` in `mode`, with the comparison against the exact value (the rational
counterpart of `compoundPrecRound`). The rational `r = 1 + q` is formed exactly (its size is that
of `q`); `r < 0` gives `NaN`, and otherwise the integer power is `ratPowLimPrecRound r n`, which
never forms a long `r^n`: one correctly rounded division of exact powers when they are short
(`ratPowIntCheap`), Ziv's loop on `exp (n ln r)` otherwise. Special values as for floats:
`n = 0` gives `1` (for `q ≥ −1`), `q = −1` gives `0` for `n > 0` and `+∞` for `n < 0`. The
specification `compoundRatPrecRound_eq` is in `Equiv/CompoundRat.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `(1 + q)^n` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` unless the value is `0` or `+∞`). -/
def compoundRatPrecRound (q : AzRat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  let r := q + 1
  if r < 0 then (nan, .eq) else ratPowLimPrecRound r (ofAzInt n) p mode

/-- `(1 + q)^n` rounded to nearest at precision `p`. -/
def compoundRat (q : AzRat) (n : AzInt) (p : Nat) : AzBigExpFloat :=
  (compoundRatPrecRound q n p .Nearest).1

end Azurite.AzBigExpFloat
