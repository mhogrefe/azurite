/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.NearRound
public import Azurite.AzBigExpFloat.Beta
public import Azurite.AzBigExpFloat.Pow
public import Azurite.AzNat.Combinatorics.Factorial
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Rounding a value that is extremely close to a simple one

`(x)ₙ` and `1/((x − 1) ⋯ (x − n))` are, for a huge or a tiny `x`, a simple leading term times a
factor within `2^(−E)` of `1`, where `E` is about the exponent of `x`.  When the leading term is a short
number, Ziv's loop needs about `E` bits to see on which side of it the value lies.  Here the
side is known, and one test of `roundingPossible` with the leading term at the open end of the
bracket answers (`nearFactor?`, `AzBigExpFloat/NearRound.lean`).

* **A huge `x`** (`pochHuge?`): `(x)ₙ = xⁿ ∏ (1 + j/x)` and
  `1/((x − 1) ⋯ (x − n)) = x^(−n) / ∏ (1 − j/x)`; the power is taken by `powPrecRound`, exact
  where it fits.
* **A tiny `x`** (`pochTiny?`): `(x)ₙ = x (n − 1)! ∏ (1 + x/j)` and
  `1/((x − 1) ⋯ (x − n)) = (−1)ⁿ/n! / ∏ (1 − x/j)`, for `n ≤ p + 64` (beyond, the factorial has
  too many bits to be close to a short number).

The specifications are in `Equiv/PochhammerNear.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- An enclosure of `x^y` from two directed roundings at `P` bits (a point where the power
fits). -/
def powEncl (x y : AzBigExpFloat) (P : Nat) : Encl :=
  ((powPrecRound x y P .Floor).1, (powPrecRound x y P .Ceiling).1)

/-- **A huge `x`**: `(x)ₙ` (`n ≥ 2`), or its counterpart `1/((x − 1) ⋯ (x − n))` (`n ≥ 1`) for `recip`. -/
def pochHuge? (recip : Bool) (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let ex := expOf x
  let s := n.log2 + 1
  if ex.sign && decide (2 * s + 2 + p + nearGuard ≤ ex.abs.toNat) then
    let y := ofAzNat (AzNat.ofNat n)
    firstSome? (fun P => nearSigned? (x.isNegative && n % 2 == 1)
      (powEncl x.abs (if recip then -y else y) P) (!x.isNegative) (ex.abs.toNat - (2 * s + 2)) P p mode)
      3 (p + nearGuard)
  else none

/-- **A tiny `x`**: `(x)ₙ` (`n ≥ 2`), or its counterpart `1/((x − 1) ⋯ (x − n))` (`n ≥ 1`) for `recip`. -/
def pochTiny? (recip : Bool) (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let ex := expOf x
  let s := n.log2 + 1
  if !ex.sign && decide (s + 1 + p + nearGuard ≤ ex.abs.toNat) && decide (n ≤ p + 64)
      && !x.isZero then
    let e := ex.abs.toNat - (s + 1)
    if recip then
      let f := ofAzNat (AzNat.factorial n)
      firstSome? (fun P => nearSigned? (n % 2 == 1)
        ((divPrecRound one f P .Floor).1, (divPrecRound one f P .Ceiling).1) (!x.isNegative) e P p mode)
        1 (p + nearGuard)
    else
      let f := AzNat.factorial (n - 1)
      let P := p + nearGuard + (x.precision?.getD 1) + f.size
      nearSigned? x.isNegative ((mulPrecRound x.abs (ofAzNat f) P .Floor).1,
        (mulPrecRound x.abs (ofAzNat f) P .Ceiling).1) (!x.isNegative) e P p mode
  else none

/-- The paths of this file, for a finite `x ≠ 0`. -/
def pochNear? (recip : Bool) (x : AzBigExpFloat) (n p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  match pochHuge? recip x n p mode with
  | some r => some r
  | none => pochTiny? recip x n p mode

end Azurite.AzBigExpFloat
