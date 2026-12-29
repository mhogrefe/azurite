/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Sum
public import Azurite.AzBigExpFloat.Mul
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Correctly rounded dot products

`dotPrecRound xs ys p mode` is `∑ xᵢ yᵢ`, rounded once to precision `p` with `mode`, with the comparison of the result against the exact value: the products are exact, and
the sum is that of `Sum.lean`, whose cost does not depend on the gaps between the exponents.  If one list is longer than the other, its additional elements are ignored.
The dot product of empty lists is `0`.

The result is `NaN` if a product is (a `NaN` factor, or a zero with an infinity) or if there are infinite products of both signs; otherwise an infinite product gives that
infinity.  `Equiv/Dot.lean` proves `dotPrecRound_eq`.
-/

namespace Azurite.AzBigExpFloat

/-- **The dot product** of two lists rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def dotPrecRound (xs ys : List AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  sumPrecRound (List.zipWith exactMul xs ys) p mode

/-- The correctly rounded (nearest, ties to even) dot product of two lists of `Float`s, with one rounding; an exact zero is `−0` only if there is a product and every
product is `−0`. -/
def dotFloat64 (xs ys : List Float) : Float :=
  let z := List.zipWith (fun x y => (isZero64 x || isZero64 y) && signNeg64 x != signNeg64 y) xs ys
  emulateFinishZ (!z.isEmpty && z.all id) (dotPrecRound (xs.map ofFloat64) (ys.map ofFloat64) 53 .Nearest)

/-- The correctly rounded (nearest, ties to even) dot product of two lists of `Float32`s, with one rounding; an exact zero is `−0` only if there is a product and every
product is `−0`. -/
def dotFloat32 (xs ys : List Float32) : Float32 :=
  let z := List.zipWith (fun x y => (isZero32 x || isZero32 y) && signNeg32 x != signNeg32 y) xs ys
  emulateFinishZ32 (!z.isEmpty && z.all id) (dotPrecRound (xs.map ofFloat32) (ys.map ofFloat32) 24 .Nearest)

end Azurite.AzBigExpFloat
