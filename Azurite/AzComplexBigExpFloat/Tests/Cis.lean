/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Cis
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `e^(iθ)` for rational angles, multiples of `π`, and angles with a period

A sample of 150 results that all agreed, with their comparisons, with mpmath at 6,000 bits (2026-12-27).
-/

open Azurite

/-- `n/d` or `n/d@e`, which is `n/d · 2^e`. -/
private def q (s : String) : AzRat :=
  let (m, e) := match s.splitOn "@" with | [m, e] => (m, e.toInt!) | _ => (s, 0)
  let r : AzRat := match m.splitOn "/" with
    | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
    | _ => (AzInt.ofInt m.toInt!).toAzRat
  if e < 0 then r >>> e.natAbs else r <<< e.natAbs

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def run (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "cisRat" => AzComplexBigExpFloat.cisRatPrecRound (q a) 53 53 .Nearest .Nearest
  | "cisPiRat" => AzComplexBigExpFloat.cisPiRatPrecRound (q a) 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.cisRatWithPeriodPrecRound (q a) (b.toNat!).toUInt64 53 53 .Nearest .Nearest

/-- `cisRat q 0`, `cisPiRat q 0` or `cisRatPer q u`, `= x y c d`: the parts with 53 bits, to nearest, and the comparisons with the
exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "cisRat 0 0 = 1.0 0.0 e e"
#guard value "cisPiRat -6/1@-200 0 = 1.0 -1.1730107448063365e-59 g g"
#guard value "cisRat -16/3@-20 0 = 0.999999999987065 -5.086263020811403e-6 g l"
#guard value "cisRatPer 21/10 3 = -0.30901699437494745 -0.9510565162951535 l g"
#guard value "cisRatPer -1637/20 7 = -0.3513748240813427 0.9362348706397372 g l"
#guard value "cisRat 58/34 0 = -0.13467555393209263 0.9908897492521981 l l"
#guard value "cisRatPer -7/7@-200 360 = 1.0 -1.0861210600058671e-62 g g"
#guard value "cisPiRat -12/1@-700 0 = 1.0 -7.166946358169265e-210 g g"

/-- The versions for floats agree with those for rationals, also for different precisions of the parts. -/
private def same (n : Int) (e : Nat) (u : UInt64) : Bool :=
  let x := (AzBigExpFloat.ofAzInt (AzInt.ofInt n)) >>> e
  let r := (AzInt.ofInt n).toAzRat >>> e
  AzComplexBigExpFloat.cisPiPrecRound x 40 53 .Floor .Up == AzComplexBigExpFloat.cisPiRatPrecRound r 40 53 .Floor .Up &&
    AzComplexBigExpFloat.cisWithPeriodPrecRound x u 40 40 .Down .Down
      == AzComplexBigExpFloat.cisRatWithPeriodPrecRound r u 40 40 .Down .Down

#guard same 5 3 360
#guard same (-1234567) 9 7
#guard same 3 1 12
