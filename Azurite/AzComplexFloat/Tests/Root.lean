/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Root
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the principal root `z^(1/n)` on `AzComplexFloat`

Special values, the signs of zeros and the two sides of the cut.  The finite values are tested in `AzComplexBigExpFloat/Tests/Root.lean`.
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

/-- `a b n = x y`: the principal root `z^(1/n)` for `z = a + bi` with 20 bits. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, n] =>
      let t := (AzComplexFloat.rootPrecRound ⟨f a, f b⟩ (AzInt.ofInt n.toInt!) 20 20 .Nearest .Nearest).1
      s!"{t.re} {t.im}" == r
    | _ => false
  | _ => false

#guard value "-8 0 3 = 1.0 1.73205"
#guard value "-8 -0 3 = 1.0 -1.73205"
#guard value "-8 -0 -3 = 0.25 0.4330125"
#guard value "0 0 3 = 0.0 0.0"
#guard value "-0 0 3 = 0.0 0.0"
#guard value "0 0 -3 = Infinity -0.0"
#guard value "0 -0 -3 = Infinity 0.0"
#guard value "4 0 2 = 2.0 0.0"
#guard value "4 -0 2 = 2.0 -0.0"
#guard value "-4 -0 2 = 0.0 -2.0"
#guard value "0 1 2 = 0.707107 0.707107"
#guard value "2 3 0 = NaN NaN"
#guard value "inf 1 3 = Infinity 0.0"
#guard value "-inf -0 3 = Infinity -Infinity"
#guard value "1 inf -3 = 0.0 -0.0"
#guard value "nan 0 3 = NaN NaN"
#guard value "2 3 1 = 2.0 3.0"

/-! ## Cube roots -/

#guard s!"{(AzComplexFloat.cbrt ⟨f "-8", f "0"⟩).re}" == "1.0"
#guard toString (AzComplexFloat.cbrtPrecRound ⟨f "-8", f "0"⟩ 53 53 .Nearest .Nearest).1.im == "1.7320508075688772"
#guard toString (AzComplexFloat.cbrtGaussianRatPrecRound (.ofParts (AzRat.ofAzInts (-27) 8) 0) 53 53 .Nearest .Nearest).1.re == "0.75"
