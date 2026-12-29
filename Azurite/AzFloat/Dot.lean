/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Misc
public import Azurite.AzBigExpFloat.Dot

@[expose] public section

/-!
# Dot products on `AzFloat`

`dotPrecRound xs ys p mode` is `AzBigExpFloat.dotPrecRound` fitted into the range of `AzFloat` (Malachite's `dot_prec_round`): the products are exact, so only the result can
overflow or underflow.  If one list is longer than the other, its additional elements are ignored.

An exact zero has the sign of a sum of the products: products that are zeros all of one sign keep it, and any other exact zero is `+0`, except `−0` in `Floor` mode; the dot
product of empty lists is `+0`.
-/

namespace Azurite.AzFloat

/-- A float with the sign of `x · y` that is a zero if the product is. -/
def productSignModel (x y : AzFloat) : AzFloat :=
  if x.isZero || y.isZero then zero (x.signBit == y.signBit) else infinity (x.signBit == y.signBit)

/-- **The dot product** of two lists, rounded once to precision `p` with `mode`. -/
def dotPrecRound (xs ys : List AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.dotPrecRound (xs.map (·.big)) (ys.map (·.big)) p mode) p mode (sumZeroSign (List.zipWith productSignModel xs ys) mode)

end Azurite.AzFloat
