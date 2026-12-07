/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Float64Emulate
public import Azurite.AzBigExpFloat.RoundScaled
public import Azurite.AzNat.SumProduct
public import Azurite.AzInt.SumProduct
public import Azurite.AzBigExpFloat.Float32Emulate
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Correctly rounded products

`productPrecRound xs p mode` is the exact product of the floats `xs`, rounded once to precision
`p` with `mode`, with the comparison of the result against the exact product — the
specification is the fold of the two-operand `Spec.mul` (so any `NaN`, or a zero together with
an infinity, give `NaN`; an infinity otherwise gives the infinity whose sign is the product of
the signs; a zero otherwise gives zero).

Unlike a sum, a product of finite floats is cheap to form exactly: the value of a finite float
is `±c · 2^w` with `c` its `p`-bit core significand, so the product is `±(∏ c) · 2^(Σ w)` — a
balanced product tree of the cores (`AzNat.product`), a sum of the scales, and one rounding
with `roundScaled`.  The exact product has `Σ p_i` bits, so the cost is that of the product
tree, `O(M(Σ p_i) log n)`; a correctly rounded result cannot be cheaper in general, since the
rounding may depend on the last bit.  The sign is the parity of the number of negative factors.

Correctness: `Equiv/Product.lean` (`productPrecRound_eq`).
-/

namespace Azurite.AzBigExpFloat

/-- The sign, core significand and scale of a finite nonzero float, whose value is
`±core · 2^scale`; `none` for `NaN`, the infinities and zero. -/
def coreParts : AzBigExpFloat → Option (Bool × AzNat × AzInt)
  | finite s e p m _ => some (s, coreSignificand p m, e - (AzNat.ofNat p).toAzInt)
  | _ => none

/-- The sign of a product: `true` (positive) when an even number of the floats is negative. -/
def productSign (xs : List AzBigExpFloat) : Bool := decide (xs.countP isNegative % 2 = 0)

/-- **The product** of a list of floats rounded to precision `p` with `mode`, and the comparison
of the result with the exact product.  `NaN` for a `NaN` factor or a zero together with an
infinity; otherwise an infinity with the sign of the product, or zero, or the rounding of the
exact finite product.  The empty product is `1`. -/
def productPrecRound (xs : List AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if xs.any isNaN then (nan, .eq)
  else
    let hasZero := xs.any isZero
    let hasInf := xs.any isInfinite
    if hasZero && hasInf then (nan, .eq)
    else if hasInf then (infinity (productSign xs), .eq)
    else if hasZero then (zero, .eq)
    else
      let parts := xs.filterMap coreParts
      roundScaled (productSign xs) (AzNat.product (parts.map fun t => t.2.1))
        (AzInt.sum (parts.map fun t => t.2.2)) p mode

/-- The correctly rounded (nearest, ties to even) product of a list of `Float`s: the exact product,
rounded once (`emulateList productPrecRound`). `NaN` if any factor is `NaN` or a zero meets an
infinity; otherwise an infinity if one occurs; `+0.0` for an exact zero (the IEEE sign of a zero
product is not reproduced); a zero has the sign of the product of the signs (Malachite's zero-sign
rule). -/
def productFloat64 (xs : List Float) : Float :=
  emulateFinishZ (xs.foldr (fun x acc => signNeg64 x != acc) false)
    (productPrecRound (xs.map ofFloat64) 53 .Nearest)

/-- The correctly rounded (nearest, ties to even) product of a list of `Float32`s: the exact
product, rounded once (`emulate32List productPrecRound`). `NaN` if any factor is `NaN` or a zero
meets an infinity; otherwise an infinity if one occurs; `+0.0` for an exact zero (the IEEE sign of a
zero product is not reproduced); a zero has the sign of the product of the signs (Malachite's
zero-sign rule). -/
def productFloat32 (xs : List Float32) : Float32 :=
  emulateFinishZ32 (xs.foldr (fun x acc => signNeg32 x != acc) false)
    (productPrecRound (xs.map ofFloat32) 24 .Nearest)

end Azurite.AzBigExpFloat
