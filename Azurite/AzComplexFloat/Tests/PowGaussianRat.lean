/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.PowGaussianRat
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `z ^ w` for Gaussian rationals on `AzComplexFloat`

The signs of zeros, powers of `0`, and results out of range.  The finite values are tested in
`AzComplexBigExpFloat/Tests/PowGaussianRat.lean`.
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `a b u v = x y`: the parts of `(a + bi) ^ (u + vi)` with 24 bits. -/
private def power (l : String) : Bool :=
  match l.splitOn " " with
  | [a, b, u, v, _, x, y] =>
    let r := (AzComplexFloat.gaussianRatPowGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q u) (q v)) 24 24
      .Nearest .Nearest).1
    toString r.re == x && toString r.im == y
  | _ => false

#guard power "-8 0 1/3 0 = 1.0 1.7320508"
#guard power "-1 0 1/2 0 = 0.0 1.0"
#guard power "-1 0 -1/2 0 = 0.0 -1.0"
#guard power "-2 0 2 0 = 4.0 0.0"
#guard power "0 -1 3 0 = 0.0 1.0"
#guard power "3/5 4/5 0 1/3 = 0.7341085 0.0"
#guard power "0 0 0 0 = 1.0 0.0"
#guard power "0 0 1/2 3 = 0.0 0.0"
#guard power "0 0 -1/2 0 = Infinity 0.0"
#guard power "0 0 -1/2 1 = Infinity NaN"
#guard power "0 0 0 1 = NaN NaN"
#guard power "2 0 10000000000 0 = Infinity 0.0"
#guard power "2 0 -10000000000 0 = 0.0 0.0"
#guard power "-2 0 10000000001/2 0 = 0.0 Infinity"
#guard AzComplexFloat.gaussianRatPowGaussianRatPrecRound (.ofParts (q "2") 0) (.ofParts (q "3") 0) 0 9 .Nearest .Nearest
  == (AzComplexFloat.nan, .eq, .eq)
