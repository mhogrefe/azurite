/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Sum
public import Azurite.AzBigExpFloat.Mul
public import Azurite.AzBigExpFloat.Interval
public import Azurite.AzBigExpFloat.AgmConstants
public import Azurite.AzBigExpFloat.LnGammaBracket

@[expose] public section

/-!
# Rounding by one exact comparison, and the parts of a complex square root

**`roundByCompare b cmp p mode`** rounds a positive number `x`, given an enclosure `b` whose relative width is
below `2^(−p−1)` and a function `cmp` that compares `x` exactly with a float.  Two numbers of `p + 1` bits
(the boundaries of the rounding to `p` bits) differ by a factor of at least `1 + 2^(−p−1)`, so `b` contains at
most one of them, `t`.  If there is none, `x` rounds like the ends of `b`; otherwise it rounds like `t`, or
like a number between `t` and an end of `b`, according to `cmp t`.  There is no loop, so the cost does not
depend on how close `x` is to `t`, and `x` may be equal to it.

**`sqrtPartPrecRound plus a b d`** is `√((|z| ± |a|)/2) / d` for `z = a + ib`, `b ≠ 0` and `d > 0` (`+` when
`plus`): the larger and the smaller part of `√z`, divided by `d`, in absolute value.

* The larger part `u` comes from directed roundings; the smaller is `|b|/(2u)`, without cancellation.
* With `X = x·d` and `T = t·d`, the sign of `x − t` is that of
  `b² ± 4|a|T² − 4T⁴ = 4 (X² − T²)(X² + T² ∓ |a|)`, a sum of three exact floats.
-/

namespace Azurite.AzBigExpFloat

/-- The rounding of a positive number to precision `p` with `mode`, from an enclosure of a relative width
below `2^(−p−1)` and an exact comparison (the `NaN` is never reached). -/
def roundByCompare (b : AzBigExpFloat × AzBigExpFloat) (cmp : AzBigExpFloat → Option Ordering) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let t := (setPrecRound b.2 (p + 1) .Floor).1
  let s := (setPrecRound b.1 (p + 1) .Ceiling).1
  match partialCompare t s with
  | some .lt => setPrecRound b.1 p mode
  | some .eq =>
    match cmp t with
    | some .eq => setPrecRound t p mode
    | some .lt => setPrecRound (exactAdd b.1 t >>> (1 : Nat)) p mode
    | _ => setPrecRound (exactAdd t b.2 >>> (1 : Nat)) p mode
  | _ => (nan, .eq)

/-- An enclosure of `√((|z| + |a|)/2)`. -/
def sqrtLargeEncl (a b : AzBigExpFloat) (w : Nat) : Encl :=
  let l := [exactMul a a, exactMul b b]
  let r := Encl.sqrt w ((sumPrecRound l w .Floor).1, (sumPrecRound l w .Ceiling).1)
  Encl.sqrt w (Encl.half (Encl.add w r (Encl.exact a.abs)))

/-- An enclosure of `√((|z| ± |a|)/2) / d`. -/
def sqrtPartEncl (plus : Bool) (a b d : AzBigExpFloat) (w : Nat) : Encl :=
  let u := sqrtLargeEncl a b w
  Encl.div w (if plus then u else Encl.half (Encl.div w (Encl.exact b.abs) u)) (Encl.exact d)

/-- The comparison of `√((|z| ± |a|)/2) / d` with `t > 0`. -/
def sqrtPartCompare (plus : Bool) (a b d t : AzBigExpFloat) : Option Ordering :=
  let T := exactMul t d
  let T2 := exactMul T T
  let m := exactMul a.abs T2 <<< (2 : Nat)
  partialCompare (sumPrecRound [exactMul b b, if plus then m else -m, -(exactMul T2 T2 <<< (2 : Nat))]
    2 .Floor).1 zero

/-- `√((|z| ± |a|)/2) / d` for `z = a + ib`, `b ≠ 0`, `d > 0`, rounded to precision `p` with `mode`, with the
comparison against the exact value. -/
def sqrtPartPrecRound (plus : Bool) (a b d : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  roundByCompare (sqrtPartEncl plus a b d (p + 72)) (sqrtPartCompare plus a b d) p mode

end Azurite.AzBigExpFloat
