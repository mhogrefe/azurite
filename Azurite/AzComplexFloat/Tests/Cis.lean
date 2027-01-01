/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Cis
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `e^(iθ)` for rational angles, multiples of `π`, and angles with a period, as an `AzComplexFloat`

Exact values with the signs of their zeros (a zero sine has the sign of the angle), and undefined ones.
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

private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "nan" => .nan | "-0" => .zero false | "0" => .posZero
  | _ => .ofBig (AzBigExpFloat.ofAzRatRound (q s) 200 .Nearest).1

private def run (fn a b : String) : AzComplexFloat.Rounded := match fn with
  | "cisRat" => AzComplexFloat.cisRatPrecRound (q a) 20 20 .Nearest .Nearest
  | "cisPiRat" => AzComplexFloat.cisPiRatPrecRound (q a) 20 20 .Nearest .Nearest
  | "cisFPi" => AzComplexFloat.cisPiPrecRound (f a) 20 20 .Nearest .Nearest
  | "cisFPer" => AzComplexFloat.cisWithPeriodPrecRound (f a) (b.toNat!).toUInt64 20 20 .Nearest .Nearest
  | _ => AzComplexFloat.cisRatWithPeriodPrecRound (q a) (b.toNat!).toUInt64 20 20 .Nearest .Nearest

/-- `fn a u = x y c d`: the parts with 20 bits, to nearest, and the comparisons with the exact values (`e`, `l` or `g`); `cisFPi` and
`cisFPer` have a float argument, and `u` is the period. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "cisRat 0 0 = 1.0 0.0 e e"
#guard value "cisRat 1/3 0 = 0.944957 0.3271947 l l"
#guard value "cisRat -7/3 0 = -0.690758 -0.723086 g l"
#guard value "cisPiRat 0 0 = 1.0 0.0 e e"
#guard value "cisPiRat 1 0 = -1.0 0.0 e e"
#guard value "cisPiRat -1 0 = -1.0 -0.0 e e"
#guard value "cisPiRat 1/2 0 = 0.0 1.0 e e"
#guard value "cisPiRat -1/2 0 = 0.0 -1.0 e e"
#guard value "cisPiRat 3/2 0 = 0.0 -1.0 e e"
#guard value "cisPiRat 2 0 = 1.0 0.0 e e"
#guard value "cisPiRat -2 0 = 1.0 -0.0 e e"
#guard value "cisPiRat 1/3 0 = 0.5 0.866025 e l"
#guard value "cisFPi 0 0 = 1.0 0.0 e e"
#guard value "cisFPi 1 0 = -1.0 0.0 e e"
#guard value "cisFPi -1 0 = -1.0 -0.0 e e"
#guard value "cisFPi 1/2 0 = 0.0 1.0 e e"
#guard value "cisFPi -1/2 0 = 0.0 -1.0 e e"
#guard value "cisFPi 3/2 0 = 0.0 -1.0 e e"
#guard value "cisFPi 2 0 = 1.0 0.0 e e"
#guard value "cisFPi -2 0 = 1.0 -0.0 e e"
#guard value "cisFPi 1/3 0 = 0.5 0.866025 g l"
#guard value "cisRatPer 0 0 = NaN NaN e e"
#guard value "cisRatPer 0 360 = 1.0 0.0 e e"
#guard value "cisRatPer -30 0 = NaN NaN e e"
#guard value "cisRatPer -30 360 = 0.866025 -0.5 l e"
#guard value "cisRatPer 45 0 = NaN NaN e e"
#guard value "cisRatPer 45 360 = 0.707107 0.707107 l l"
#guard value "cisRatPer 90 0 = NaN NaN e e"
#guard value "cisRatPer 90 360 = 0.0 1.0 e e"
#guard value "cisRatPer -180 0 = NaN NaN e e"
#guard value "cisRatPer -180 360 = -1.0 -0.0 e e"
#guard value "cisRatPer 270 0 = NaN NaN e e"
#guard value "cisRatPer 270 360 = 0.0 -1.0 e e"
#guard value "cisFPer 0 360 = 1.0 0.0 e e"
#guard value "cisFPer -0 360 = 1.0 -0.0 e e"
#guard value "cisFPer -30 360 = 0.866025 -0.5 l e"
#guard value "cisFPer 90 360 = 0.0 1.0 e e"
#guard value "cisFPer -180 360 = -1.0 -0.0 e e"
#guard value "cisFPer inf 360 = NaN NaN e e"
#guard value "cisFPer nan 360 = NaN NaN e e"
#guard value "cisFPi -0 0 = 1.0 -0.0 e e"
#guard value "cisFPi inf 0 = NaN NaN e e"
