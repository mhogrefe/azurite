/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Arith
public import Azurite.AzBigExpFloat.Compound

@[expose] public section

/-!
# The compound function on `AzFloat`

`(1 + x)^n` (Malachite's `compound_prec_round`): the `AzBigExpFloat` result followed by
`fitRange`. The result is never negative, and a zero result is `+0`.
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

end Azurite.AzFloat
