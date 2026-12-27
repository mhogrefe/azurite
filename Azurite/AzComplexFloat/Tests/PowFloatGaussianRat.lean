/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.PowFloatGaussianRat
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `z ^ w` for a Gaussian rational `w` on `AzComplexFloat`

The two sides of the branch cut, the signs of zero parts, zero and infinite bases, and results out of range.  The finite
values are tested in `AzComplexBigExpFloat/Tests/PowFloatGaussianRat.lean`.
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

/-- `a b u v = x y`: the parts of `(a + bi) ^ (u + vi)` with 20 bits. -/
private def power (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, u, v] =>
      let t := (AzComplexFloat.powGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q u) (q v)) 20 20 .Nearest .Nearest).1
      s!"{t.re} {t.im}" == r
    | _ => false
  | _ => false

/-! ## Finite bases: the branch cut and the signs of zeros -/

#guard power "-2 0 1/2 0 = 0.0 1.414213"
#guard power "-2 -0 1/2 0 = 0.0 -1.414213"
#guard power "-8 0 1/3 0 = 1.0 1.73205"
#guard power "-8 -0 1/3 0 = 1.0 -1.73205"
#guard power "-8 0 2/3 0 = -2.0 3.4641"
#guard power "-8 -0 2/3 0 = -2.0 -3.4641"
#guard power "-1 0 1/2 0 = 0.0 1.0"
#guard power "-4 -0 1/2 0 = 0.0 -2.0"
#guard power "1 0 1/3 2/7 = 1.0 0.0"
#guard power "1 -0 1/3 2/7 = 1.0 -0.0"
#guard power "0 1 2/3 0 = 0.5 0.866025"
#guard power "0 -1 2/3 0 = 0.5 -0.866025"
#guard power "-1 1 2/3 0 = 0.0 1.25992"
#guard power "-1 -1 2/3 0 = 0.0 -1.25992"
#guard power "1 1 -2 0 = 0.0 -0.5"
#guard power "1 -1 4/3 0 = 0.7937 -1.37473"
#guard power "3 4 1/2 0 = 2.0 1.0"
#guard power "3 -4 1/2 0 = 2.0 -1.0"
#guard power "-7 24 1/2 0 = 3.0 4.0"
#guard power "-7 -24 1/2 0 = 3.0 -4.0"
#guard power "-1 0 1/2 1/3 = 0.0 0.3509197"
#guard power "-1 -0 1/2 1/3 = 0.0 -2.849655"
#guard power "0 1 1/3 1/5 = 0.632547 0.3652015"

/-! ## Zeros -/

#guard power "0 0 1/3 0 = 0.0 0.0"
#guard power "-0 0 1/3 0 = 0.0 0.0"
#guard power "0 -0 1/3 0 = 0.0 -0.0"
#guard power "-0 -0 1/3 0 = 0.0 -0.0"
#guard power "0 0 -1/3 0 = Infinity -0.0"
#guard power "-0 0 -1/3 0 = Infinity -Infinity"
#guard power "0 -0 -1/3 0 = Infinity 0.0"
#guard power "-0 -0 -2/3 0 = -Infinity Infinity"
#guard power "0 0 0 1/3 = NaN NaN"
#guard power "0 0 1/3 1/7 = 0.0 0.0"

/-! ## Infinite bases and `NaN` -/

#guard power "inf -5 1/3 0 = Infinity -0.0"
#guard power "inf 5 1/3 0 = Infinity 0.0"
#guard power "-inf 5 1/3 0 = Infinity Infinity"
#guard power "-inf -5 2/3 0 = -Infinity -Infinity"
#guard power "-inf inf 2/3 0 = 0.0 Infinity"
#guard power "inf 0 -1/3 0 = 0.0 -0.0"
#guard power "inf -0 -1/3 0 = 0.0 0.0"
#guard power "nan 0 1/3 0 = NaN NaN"
#guard power "nan 0 0 0 = 1.0 0.0"

/-! ## Results out of range -/

#guard power "1@900000000 0 5/2 0 = Infinity 0.0"
#guard power "1@-900000000 0 5/2 0 = 0.0 0.0"
#guard power "1@900000000 1@900000000 -5/2 0 = -0.0 -0.0"
#guard power "-1@900000000 0 5/2 0 = 0.0 Infinity"
