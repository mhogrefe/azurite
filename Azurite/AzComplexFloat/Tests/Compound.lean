/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Compound
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `(1 + z)^n` on `AzComplexFloat`

Special values, the signs of zeros and results out of range.  The finite values are tested in `AzComplexBigExpFloat/Tests/Compound.lean`.
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

/-- `a b n = x y`: `(1 + z)^n` for `z = a + bi` with 20 bits. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, n] =>
      let t := (AzComplexFloat.compoundPrecRound ⟨f a, f b⟩ (AzInt.ofInt n.toInt!) 20 20 .Nearest .Nearest).1
      s!"{t.re} {t.im}" == r
    | _ => false
  | _ => false

#guard value "-1 0 -1 = Infinity -0.0"
#guard value "-1 -0 -1 = Infinity 0.0"
#guard value "-1 0 2 = 0.0 0.0"
#guard value "-1 0 0 = 1.0 0.0"
#guard value "nan nan 0 = 1.0 0.0"
#guard value "inf 0 3 = Infinity 0.0"
#guard value "-inf 0 3 = -Infinity 0.0"
#guard value "-inf -0 3 = -Infinity -0.0"
#guard value "inf 0 -2 = 0.0 -0.0"
#guard value "2 inf 2 = -Infinity 0.0"
#guard value "nan 0 2 = NaN NaN"
#guard value "-3 0 3 = -8.0 0.0"
#guard value "-2 -0 3 = -1.0 -0.0"
#guard value "-1 1 2 = -1.0 0.0"
#guard value "-1 -1 2 = -1.0 -0.0"
#guard value "0 1 2 = 0.0 2.0"
#guard value "0 0 -3 = 1.0 -0.0"
#guard value "-0 -0 3 = 1.0 -0.0"
#guard value "2 5 7 = 137112.0 1.8364e5"
#guard value "1@-1000000000 1@-1000000000 3 = 1.0 6.50339e-301029996"
#guard value "3@1000000000 1 2 = Infinity 2.767786e301029996"
#guard value "3@1000000000 1 -2 = 0.0 -0.0"
