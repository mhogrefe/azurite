/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.SinhCosh
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `sinh z` and `cosh z` on `AzComplexFloat`

All 49 combinations of `0`, `−0`, `1`, `−2`, `∞`, `−∞` and `NaN` for both functions, with the special values, the signs of zeros
and the comparisons, which all agreed with a separate model of the specification (2026-12-27); and arguments with huge and
tiny parts.  The finite values are tested in `AzComplexBigExpFloat/Tests/SinhCosh.lean`.
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

/-- `fn a b = x y c d`: the parts of `sinh (a + bi)` or `cosh (a + bi)` with 20 bits, and the comparisons with the exact
values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] =>
      let t := if fn == "sinh" then AzComplexFloat.sinhPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
        else AzComplexFloat.coshPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Special values and signs of zeros -/

#guard value "sinh 0 0 = 0.0 0.0 e e"
#guard value "sinh 0 -0 = 0.0 -0.0 e e"
#guard value "sinh 0 1 = 0.0 0.841471 e l"
#guard value "sinh 0 -2 = -0.0 -0.909297 e g"
#guard value "sinh 0 inf = 0.0 NaN e e"
#guard value "sinh 0 -inf = 0.0 NaN e e"
#guard value "sinh 0 nan = 0.0 NaN e e"
#guard value "sinh -0 0 = -0.0 0.0 e e"
#guard value "sinh -0 -0 = -0.0 -0.0 e e"
#guard value "sinh -0 1 = -0.0 0.841471 e l"
#guard value "sinh -0 -2 = 0.0 -0.909297 e g"
#guard value "sinh -0 inf = -0.0 NaN e e"
#guard value "sinh -0 -inf = -0.0 NaN e e"
#guard value "sinh -0 nan = -0.0 NaN e e"
#guard value "sinh 1 0 = 1.175201 0.0 g e"
#guard value "sinh 1 -0 = 1.175201 -0.0 g e"
#guard value "sinh 1 1 = 0.634964 1.298458 g g"
#guard value "sinh 1 -2 = -0.489056 -1.40312 g l"
#guard value "sinh 1 inf = NaN NaN e e"
#guard value "sinh 1 -inf = NaN NaN e e"
#guard value "sinh 1 nan = NaN NaN e e"
#guard value "sinh -2 0 = -3.62686 0.0 l e"
#guard value "sinh -2 -0 = -3.62686 -0.0 l e"
#guard value "sinh -2 1 = -1.9596 3.16578 g g"
#guard value "sinh -2 -2 = 1.509306 -3.420956 l l"
#guard value "sinh -2 inf = NaN NaN e e"
#guard value "sinh -2 -inf = NaN NaN e e"
#guard value "sinh -2 nan = NaN NaN e e"
#guard value "sinh inf 0 = Infinity 0.0 e e"
#guard value "sinh inf -0 = Infinity -0.0 e e"
#guard value "sinh inf 1 = Infinity Infinity e e"
#guard value "sinh inf -2 = -Infinity -Infinity e e"
#guard value "sinh inf inf = Infinity NaN e e"
#guard value "sinh inf -inf = Infinity NaN e e"
#guard value "sinh inf nan = Infinity NaN e e"
#guard value "sinh -inf 0 = -Infinity 0.0 e e"
#guard value "sinh -inf -0 = -Infinity -0.0 e e"
#guard value "sinh -inf 1 = -Infinity Infinity e e"
#guard value "sinh -inf -2 = Infinity -Infinity e e"
#guard value "sinh -inf inf = -Infinity NaN e e"
#guard value "sinh -inf -inf = -Infinity NaN e e"
#guard value "sinh -inf nan = -Infinity NaN e e"
#guard value "sinh nan 0 = NaN 0.0 e e"
#guard value "sinh nan -0 = NaN -0.0 e e"
#guard value "sinh nan 1 = NaN NaN e e"
#guard value "sinh nan -2 = NaN NaN e e"
#guard value "sinh nan inf = NaN NaN e e"
#guard value "sinh nan -inf = NaN NaN e e"
#guard value "sinh nan nan = NaN NaN e e"
#guard value "cosh 0 0 = 1.0 0.0 e e"
#guard value "cosh 0 -0 = 1.0 -0.0 e e"
#guard value "cosh 0 1 = 0.540302 0.0 l e"
#guard value "cosh 0 -2 = -0.4161468 -0.0 g e"
#guard value "cosh 0 inf = NaN 0.0 e e"
#guard value "cosh 0 -inf = NaN -0.0 e e"
#guard value "cosh 0 nan = NaN 0.0 e e"
#guard value "cosh -0 0 = 1.0 -0.0 e e"
#guard value "cosh -0 -0 = 1.0 0.0 e e"
#guard value "cosh -0 1 = 0.540302 -0.0 l e"
#guard value "cosh -0 -2 = -0.4161468 0.0 g e"
#guard value "cosh -0 inf = NaN -0.0 e e"
#guard value "cosh -0 -inf = NaN 0.0 e e"
#guard value "cosh -0 nan = NaN -0.0 e e"
#guard value "cosh 1 0 = 1.543081 0.0 g e"
#guard value "cosh 1 -0 = 1.543081 -0.0 g e"
#guard value "cosh 1 1 = 0.83373 0.988897 l l"
#guard value "cosh 1 -2 = -0.642148 -1.068607 g g"
#guard value "cosh 1 inf = NaN NaN e e"
#guard value "cosh 1 -inf = NaN NaN e e"
#guard value "cosh 1 nan = NaN NaN e e"
#guard value "cosh -2 0 = 3.762196 -0.0 l e"
#guard value "cosh -2 -0 = 3.762196 0.0 l e"
#guard value "cosh -2 1 = 2.032722 -3.0519 l l"
#guard value "cosh -2 -2 = -1.565626 3.297894 l l"
#guard value "cosh -2 inf = NaN NaN e e"
#guard value "cosh -2 -inf = NaN NaN e e"
#guard value "cosh -2 nan = NaN NaN e e"
#guard value "cosh inf 0 = Infinity 0.0 e e"
#guard value "cosh inf -0 = Infinity -0.0 e e"
#guard value "cosh inf 1 = Infinity Infinity e e"
#guard value "cosh inf -2 = -Infinity -Infinity e e"
#guard value "cosh inf inf = Infinity NaN e e"
#guard value "cosh inf -inf = Infinity NaN e e"
#guard value "cosh inf nan = Infinity NaN e e"
#guard value "cosh -inf 0 = Infinity -0.0 e e"
#guard value "cosh -inf -0 = Infinity 0.0 e e"
#guard value "cosh -inf 1 = Infinity -Infinity e e"
#guard value "cosh -inf -2 = -Infinity Infinity e e"
#guard value "cosh -inf inf = Infinity NaN e e"
#guard value "cosh -inf -inf = Infinity NaN e e"
#guard value "cosh -inf nan = Infinity NaN e e"
#guard value "cosh nan 0 = NaN 0.0 e e"
#guard value "cosh nan -0 = NaN -0.0 e e"
#guard value "cosh nan 1 = NaN NaN e e"
#guard value "cosh nan -2 = NaN NaN e e"
#guard value "cosh nan inf = NaN NaN e e"
#guard value "cosh nan -inf = NaN NaN e e"
#guard value "cosh nan nan = NaN NaN e e"
#guard (AzComplexFloat.sinhPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN

/-! ## Huge and tiny parts -/

#guard value "sinh 1@60 1 = Infinity Infinity g g"
#guard value "cosh -1@60 1 = Infinity -Infinity g l"
#guard value "sinh 1@45 1@-1000000000 = Infinity Infinity g g"
#guard value "cosh 1@900000000 2 = -Infinity Infinity l g"
#guard value "sinh -1@900000000 -1 = -Infinity -Infinity l l"
#guard value "sinh 1@-1000000000 1@-1000000000 = 2.1678e-301029996 2.1678e-301029996 g l"
#guard value "cosh 1@-900000000 -1@-900000000 = 1.0 -0.0 g g"
#guard value "sinh 700000000 3 = -1.063844e304006137 1.516474e304006136 g g"
#guard value "cosh -800000000 3 = -Infinity -Infinity l l"
