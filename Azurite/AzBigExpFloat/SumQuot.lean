/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Sum
public import Azurite.AzBigExpFloat.Div
public import Azurite.AzBigExpFloat.Mul

@[expose] public section

/-!
# A correctly rounded quotient of two sums

`sumQuotPrecRound xs ys p mode` is `(x₁ + … + xₘ) / (y₁ + … + yₙ)` with a single rounding, for finite
terms and a positive divisor.  Neither sum is formed exactly, so the cost does not depend on the gaps
between the exponents of the terms (`1 + 2^(2^30)` has a billion bits), and there is no Ziv loop:

1. The sums rounded down and up to `w = p + 72` bits give bounds `l ≤ q ≤ u` of the quotient.
2. The boundaries of the rounding to `p` bits are the numbers of `p + 1` bits.  Let `t` be the greatest
   one that is at most `u`, and `s` the least one that is at least `l`.  If `t < s` there is none in
   `[l, u]`, and the quotient rounds like `l`.
3. If `t = s` it is the only one, and the sign of `x₁ + … + xₘ − t·y₁ − … − t·yₙ`, a sum of floats
   (`sumPrecRound`), says on which side of `t` the quotient lies.  It then rounds like `t`, or like the
   midpoint of `t` and the bound on that side.
4. If `t > s`, which does not happen since the bounds are close, the sums are formed exactly.

`Equiv/SumQuot.lean` proves `sumQuotPrecRound_eq`.
-/

namespace Azurite.AzBigExpFloat

/-- Bounds of the quotient of two sums, from the sums rounded to `w` bits (the divisor must be
positive). -/
def sumQuotBounds (xs ys : List AzBigExpFloat) (w : Nat) : AzBigExpFloat × AzBigExpFloat :=
  let nl := (sumPrecRound xs w .Floor).1
  let nh := (sumPrecRound xs w .Ceiling).1
  let dl := (sumPrecRound ys w .Floor).1
  let dh := (sumPrecRound ys w .Ceiling).1
  ((divPrecRound nl (if lt nl zero then dl else dh) w .Floor).1,
    (divPrecRound nh (if lt nh zero then dh else dl) w .Ceiling).1)

/-- `(x₁ + … + xₘ) / (y₁ + … + yₙ)` for finite terms and a positive divisor, rounded once to precision
`p` with `mode`, and the comparison with the exact value. -/
def sumQuotPrecRound (xs ys : List AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  let b := sumQuotBounds xs ys (p + 72)
  let t := (setPrecRound b.2 (p + 1) .Floor).1
  let s := (setPrecRound b.1 (p + 1) .Ceiling).1
  match partialCompare t s with
  | some .lt => setPrecRound b.1 p mode
  | some .eq =>
    match partialCompare (sumPrecRound (xs ++ ys.map fun y => -exactMul t y) 2 .Floor).1 zero with
    | some .eq => setPrecRound t p mode
    | some .lt => setPrecRound (exactAdd b.1 t >>> (1 : Nat)) p mode
    | _ => setPrecRound (exactAdd t b.2 >>> (1 : Nat)) p mode
  | _ => divPrecRound (exactSum xs) (exactSum ys) p mode

end Azurite.AzBigExpFloat
