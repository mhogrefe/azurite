/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.SinCos
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `sin z` and `cos z` on `AzComplexFloat`

All 49 combinations of `0`, `−0`, `1`, `−2`, `∞`, `−∞` and `NaN` for both functions: the special values and the signs of zeros,
which all agreed with a separate model of the specification through `sinh` and `cosh` (2026-12-26); and arguments with huge
and tiny parts.  The finite values are tested in `AzComplexBigExpFloat/Tests/SinCos.lean`.
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

/-- `fn a b = x y`: the parts of `sin (a + bi)` or `cos (a + bi)` with 20 bits. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] =>
      let t := if fn == "sin" then (AzComplexFloat.sinPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest).1
        else (AzComplexFloat.cosPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest).1
      s!"{t.re} {t.im}" == r
    | _ => false
  | _ => false

/-! ## Special values and signs of zeros -/

#guard value "sin 0 0 = 0.0 0.0"
#guard value "sin 0 -0 = 0.0 -0.0"
#guard value "sin 0 1 = 0.0 1.175201"
#guard value "sin 0 -2 = 0.0 -3.62686"
#guard value "sin 0 inf = 0.0 Infinity"
#guard value "sin 0 -inf = 0.0 -Infinity"
#guard value "sin 0 nan = 0.0 NaN"
#guard value "sin -0 0 = -0.0 0.0"
#guard value "sin -0 -0 = -0.0 -0.0"
#guard value "sin -0 1 = -0.0 1.175201"
#guard value "sin -0 -2 = -0.0 -3.62686"
#guard value "sin -0 inf = -0.0 Infinity"
#guard value "sin -0 -inf = -0.0 -Infinity"
#guard value "sin -0 nan = -0.0 NaN"
#guard value "sin 1 0 = 0.841471 0.0"
#guard value "sin 1 -0 = 0.841471 -0.0"
#guard value "sin 1 1 = 1.298458 0.634964"
#guard value "sin 1 -2 = 3.16578 -1.9596"
#guard value "sin 1 inf = Infinity Infinity"
#guard value "sin 1 -inf = Infinity -Infinity"
#guard value "sin 1 nan = NaN NaN"
#guard value "sin -2 0 = -0.909297 -0.0"
#guard value "sin -2 -0 = -0.909297 0.0"
#guard value "sin -2 1 = -1.40312 -0.489056"
#guard value "sin -2 -2 = -3.420956 1.509306"
#guard value "sin -2 inf = -Infinity -Infinity"
#guard value "sin -2 -inf = -Infinity Infinity"
#guard value "sin -2 nan = NaN NaN"
#guard value "sin inf 0 = NaN 0.0"
#guard value "sin inf -0 = NaN -0.0"
#guard value "sin inf 1 = NaN NaN"
#guard value "sin inf -2 = NaN NaN"
#guard value "sin inf inf = NaN Infinity"
#guard value "sin inf -inf = NaN -Infinity"
#guard value "sin inf nan = NaN NaN"
#guard value "sin -inf 0 = NaN 0.0"
#guard value "sin -inf -0 = NaN -0.0"
#guard value "sin -inf 1 = NaN NaN"
#guard value "sin -inf -2 = NaN NaN"
#guard value "sin -inf inf = NaN Infinity"
#guard value "sin -inf -inf = NaN -Infinity"
#guard value "sin -inf nan = NaN NaN"
#guard value "sin nan 0 = NaN 0.0"
#guard value "sin nan -0 = NaN -0.0"
#guard value "sin nan 1 = NaN NaN"
#guard value "sin nan -2 = NaN NaN"
#guard value "sin nan inf = NaN Infinity"
#guard value "sin nan -inf = NaN -Infinity"
#guard value "sin nan nan = NaN NaN"
#guard value "cos 0 0 = 1.0 -0.0"
#guard value "cos 0 -0 = 1.0 0.0"
#guard value "cos 0 1 = 1.543081 -0.0"
#guard value "cos 0 -2 = 3.762196 0.0"
#guard value "cos 0 inf = Infinity -0.0"
#guard value "cos 0 -inf = Infinity 0.0"
#guard value "cos 0 nan = NaN 0.0"
#guard value "cos -0 0 = 1.0 0.0"
#guard value "cos -0 -0 = 1.0 -0.0"
#guard value "cos -0 1 = 1.543081 0.0"
#guard value "cos -0 -2 = 3.762196 -0.0"
#guard value "cos -0 inf = Infinity 0.0"
#guard value "cos -0 -inf = Infinity -0.0"
#guard value "cos -0 nan = NaN -0.0"
#guard value "cos 1 0 = 0.540302 -0.0"
#guard value "cos 1 -0 = 0.540302 0.0"
#guard value "cos 1 1 = 0.83373 -0.988897"
#guard value "cos 1 -2 = 2.032722 3.0519"
#guard value "cos 1 inf = Infinity -Infinity"
#guard value "cos 1 -inf = Infinity Infinity"
#guard value "cos 1 nan = NaN NaN"
#guard value "cos -2 0 = -0.4161468 0.0"
#guard value "cos -2 -0 = -0.4161468 -0.0"
#guard value "cos -2 1 = -0.642148 1.068607"
#guard value "cos -2 -2 = -1.565626 -3.297894"
#guard value "cos -2 inf = -Infinity Infinity"
#guard value "cos -2 -inf = -Infinity -Infinity"
#guard value "cos -2 nan = NaN NaN"
#guard value "cos inf 0 = NaN -0.0"
#guard value "cos inf -0 = NaN 0.0"
#guard value "cos inf 1 = NaN NaN"
#guard value "cos inf -2 = NaN NaN"
#guard value "cos inf inf = Infinity NaN"
#guard value "cos inf -inf = Infinity NaN"
#guard value "cos inf nan = NaN NaN"
#guard value "cos -inf 0 = NaN 0.0"
#guard value "cos -inf -0 = NaN -0.0"
#guard value "cos -inf 1 = NaN NaN"
#guard value "cos -inf -2 = NaN NaN"
#guard value "cos -inf inf = Infinity NaN"
#guard value "cos -inf -inf = Infinity NaN"
#guard value "cos -inf nan = NaN NaN"
#guard value "cos nan 0 = NaN -0.0"
#guard value "cos nan -0 = NaN 0.0"
#guard value "cos nan 1 = NaN NaN"
#guard value "cos nan -2 = NaN NaN"
#guard value "cos nan inf = Infinity NaN"
#guard value "cos nan -inf = Infinity NaN"
#guard value "cos nan nan = NaN NaN"

/-! ## Huge and tiny parts -/

#guard value "sin 1 1@60 = Infinity Infinity"
#guard value "cos 1 -1@60 = Infinity Infinity"
#guard value "sin 1@-1000000000 1@45 = Infinity Infinity"
#guard value "cos 2 1@900000000 = -Infinity -Infinity"
#guard value "sin -1 -1@900000000 = -Infinity -Infinity"
#guard value "sin 1@-1000000000 1@-1000000000 = 2.1678e-301029996 2.1678e-301029996"
#guard value "cos 1@-900000000 -1@-900000000 = 1.0 0.0"
#guard value "sin 3 700000000 = 1.516474e304006136 -1.063844e304006137"
#guard value "cos 3 -800000000 = -Infinity Infinity"
#guard (AzComplexFloat.sinCos ⟨f "1", f "2"⟩) == (AzComplexFloat.sin ⟨f "1", f "2"⟩, AzComplexFloat.cos ⟨f "1", f "2"⟩)
