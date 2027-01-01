/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Interval
public import Azurite.AzBigExpFloat.Ziv
public import Azurite.AzBigExpFloat.Compare
public import Azurite.AzBigExpFloat.Sum
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Rounding a value that is extremely close to a simple one

For a value `c F`, with a factor `F` within `2^(−e)` of `1` on a known side, one test of
`roundingPossible` with `c` at the open end of the bracket answers, where Ziv's loop needs about `e`
bits whenever `c` is a short number.  Used next to the poles of the `Γ` family
(`AzBigExpFloat/GammaNear.lean`) and for Pochhammer's symbol (`AzBigExpFloat/PochhammerNear.lean`).
The specifications are in `Equiv/NearRound.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The result `r` of rounding `v` in the mode `−mode`, as the result of rounding `−v` in
`mode`. -/
def negResult (r : AzBigExpFloat × Ordering) : AzBigExpFloat × Ordering := (-r.1, r.2.swap)

/-- The rounding of a value in `(lo, hi]`, when the bracket determines it. -/
def roundUpTo? (lo hi : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  roundingPossible (fun P M => setPrecRound lo P M) (fun P M => setPrecRound hi P M) p mode

/-- The rounding of a value in `[lo, hi)`, when the bracket determines it. -/
def roundDownTo? (lo hi : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (roundUpTo? (-hi) (-lo) p (-mode)).map negResult

/-- The rounding of `c F` for a `c > 0` enclosed by `C` and a factor `F` in `(1, 1 + 2^(−e)]`
(`up`) or in `[1 − 2^(−e), 1)`, with the outer end formed at `P` bits. -/
def nearFactor? (C : Encl) (up : Bool) (e P p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  if lt zero C.1 then
    let k := AzInt.ofInt (-(e : Int))
    if up then roundUpTo? C.1 (addPrecRound C.2 (C.2 <<< k) P .Ceiling).1 p mode
    else roundDownTo? (subPrecRound C.1 (C.1 <<< k) P .Floor).1 C.2 p mode
  else none

/-- `nearFactor?` for `−c F` when `neg`. -/
def nearSigned? (neg : Bool) (C : Encl) (up : Bool) (e P p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  if neg then (nearFactor? C up e P p (-mode)).map negResult else nearFactor? C up e P p mode

/-- The first answer of `f` at `P`, `4 P`, `16 P`, …, `k + 1` attempts. -/
def firstSome? (f : Nat → Option (AzBigExpFloat × Ordering)) : Nat → Nat → Option (AzBigExpFloat × Ordering)
  | 0, P => f P
  | k + 1, P =>
    match f P with
    | some r => some r
    | none => firstSome? f k (4 * P)

/-- The guard bits that make a `2^(−e)` worth trying. -/
def nearGuard : Nat := zivGuardBits + 8

/-- The rounding of `c e^t` (`up`) or `c e^(−t)`, negated for `neg`, for a `c > 0` in `A` and a `t` in `(0, 1]` in `T`, from
`1 ± t < e^(±t) ≤ 1 ± t + t²`.  Where `c` itself is as close to a short number as `t` is small, and on the other side, the
side of `e^(±t)` does not decide the rounding, but the size of `t` does. -/
def nearExp? (neg up : Bool) (A T : Encl) (P p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  if lt zero A.1 && lt zero T.1 && le T.2 one then
    let q := (mulPrecRound T.2 T.2 P .Ceiling).1
    let F : Encl :=
      if up then ((addPrecRound one T.1 P .Floor).1, (addPrecRound (addPrecRound one T.2 P .Ceiling).1 q P .Ceiling).1)
      else ((subPrecRound one T.2 P .Floor).1, (addPrecRound (subPrecRound one T.1 P .Ceiling).1 q P .Ceiling).1)
    if lt zero F.1 then
      let lo := (mulPrecRound A.1 F.1 P .Floor).1
      let hi := (mulPrecRound A.2 F.2 P .Ceiling).1
      if neg then (roundUpTo? lo hi p (-mode)).map negResult else roundUpTo? lo hi p mode
    else none
  else none

/-- The answer `o`, or that of `f`. -/
def orTry (o : Option (AzBigExpFloat × Ordering)) (f : Unit → Option (AzBigExpFloat × Ordering)) :
    Option (AzBigExpFloat × Ordering) :=
  match o with
  | some r => some r
  | none => f ()

end Azurite.AzBigExpFloat
