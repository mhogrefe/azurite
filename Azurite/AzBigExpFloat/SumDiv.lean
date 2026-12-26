/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Sum
public import Azurite.AzBigExpFloat.Div

@[expose] public section

/-!
# A correctly rounded quotient of a sum

`sumDivPrecRound xs y p mode` is `(x₁ + … + xₙ) / y` with a single rounding, for a positive finite `y`.
The sum is never formed exactly, so the cost does not depend on the gaps between the exponents of the
terms, and there is no Ziv loop:

* A boundary of the rounding to `p` bits is a number `c` of `p + 1` bits, and the quotient lies on the
  same side of `c` as the sum of `c·y`, a number of at most `w = p + 1 + q` bits, `q` the precision
  of `y`.
* The sum is rounded down to `w` bits.  When this is exact it is divided by `y`.  Otherwise the sum
  lies strictly between two neighboring `w`-bit numbers, no `c·y` lies between them, and the sum can
  be replaced by any number there: their midpoint is divided by `y`.

`Equiv/SumDiv.lean` proves `sumDivPrecRound_eq`.
-/

namespace Azurite.AzBigExpFloat

/-- `(x₁ + … + xₙ) / y` for a positive finite `y`, rounded once to precision `p` with `mode`, and the
comparison with the exact value.  `NaN`s and infinities among the terms are treated as in
`sumPrecRound`. -/
def sumDivPrecRound (xs : List AzBigExpFloat) (y : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  let w := p + 1 + y.precision?.getD 0
  let lo := sumPrecRound xs w .Floor
  if lo.2 = .eq then divPrecRound lo.1 y p mode
  else divPrecRound (exactAdd lo.1 (sumPrecRound xs w .Ceiling).1 >>> (1 : Nat)) y p mode

end Azurite.AzBigExpFloat
