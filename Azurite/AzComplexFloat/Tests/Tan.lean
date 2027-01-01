/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Tan
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `tan z` and `tanh z` on `AzComplexFloat`

All 49 combinations of `0`, `−0`, `1`, `−2`, `∞`, `−∞` and `NaN` for both functions, with the special values, the signs of zeros
and the comparisons, which all agreed with a separate model of the specification (2026-12-27); and arguments with huge and
tiny parts.  The finite values are tested in `AzComplexBigExpFloat/Tests/Tan.lean`.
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

/-- `fn a b = x y c d`: the parts of `tan (a + bi)` or `tanh (a + bi)` with 20 bits, and the comparisons with the exact
values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] =>
      let t := if fn == "tan" then AzComplexFloat.tanPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
        else AzComplexFloat.tanhPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Special values and signs of zeros -/

#guard value "tanh 0 0 = 0.0 0.0 e e"
#guard value "tanh 0 -0 = 0.0 -0.0 e e"
#guard value "tanh 0 1 = 0.0 1.557407 e l"
#guard value "tanh 0 -2 = 0.0 2.18504 e l"
#guard value "tanh 0 inf = 0.0 NaN e e"
#guard value "tanh 0 -inf = 0.0 NaN e e"
#guard value "tanh 0 nan = 0.0 NaN e e"
#guard value "tanh -0 0 = -0.0 0.0 e e"
#guard value "tanh -0 -0 = -0.0 -0.0 e e"
#guard value "tanh -0 1 = -0.0 1.557407 e l"
#guard value "tanh -0 -2 = -0.0 2.18504 e l"
#guard value "tanh -0 inf = -0.0 NaN e e"
#guard value "tanh -0 -inf = -0.0 NaN e e"
#guard value "tanh -0 nan = -0.0 NaN e e"
#guard value "tanh 1 0 = 0.761594 0.0 l e"
#guard value "tanh 1 -0 = 0.761594 -0.0 l e"
#guard value "tanh 1 1 = 1.083923 0.2717524 g l"
#guard value "tanh 1 -2 = 1.166737 0.2434583 g g"
#guard value "tanh 1 inf = NaN NaN e e"
#guard value "tanh 1 -inf = NaN NaN e e"
#guard value "tanh 1 nan = NaN NaN e e"
#guard value "tanh -2 0 = -0.964027 0.0 g e"
#guard value "tanh -2 -0 = -0.964027 -0.0 g e"
#guard value "tanh -2 1 = -1.014793 0.0338128 g l"
#guard value "tanh -2 -2 = -1.023836 0.02839294 l l"
#guard value "tanh -2 inf = NaN NaN e e"
#guard value "tanh -2 -inf = NaN NaN e e"
#guard value "tanh -2 nan = NaN NaN e e"
#guard value "tanh inf 0 = 1.0 0.0 e e"
#guard value "tanh inf -0 = 1.0 -0.0 e e"
#guard value "tanh inf 1 = 1.0 0.0 e e"
#guard value "tanh inf -2 = 1.0 0.0 e e"
#guard value "tanh inf inf = 1.0 0.0 e e"
#guard value "tanh inf -inf = 1.0 -0.0 e e"
#guard value "tanh inf nan = 1.0 0.0 e e"
#guard value "tanh -inf 0 = -1.0 0.0 e e"
#guard value "tanh -inf -0 = -1.0 -0.0 e e"
#guard value "tanh -inf 1 = -1.0 0.0 e e"
#guard value "tanh -inf -2 = -1.0 0.0 e e"
#guard value "tanh -inf inf = -1.0 0.0 e e"
#guard value "tanh -inf -inf = -1.0 -0.0 e e"
#guard value "tanh -inf nan = -1.0 0.0 e e"
#guard value "tanh nan 0 = NaN 0.0 e e"
#guard value "tanh nan -0 = NaN -0.0 e e"
#guard value "tanh nan 1 = NaN NaN e e"
#guard value "tanh nan -2 = NaN NaN e e"
#guard value "tanh nan inf = NaN NaN e e"
#guard value "tanh nan -inf = NaN NaN e e"
#guard value "tanh nan nan = NaN NaN e e"
#guard value "tan 0 0 = 0.0 0.0 e e"
#guard value "tan 0 -0 = 0.0 -0.0 e e"
#guard value "tan 0 1 = 0.0 0.761594 e l"
#guard value "tan 0 -2 = 0.0 -0.964027 e g"
#guard value "tan 0 inf = 0.0 1.0 e e"
#guard value "tan 0 -inf = 0.0 -1.0 e e"
#guard value "tan 0 nan = 0.0 NaN e e"
#guard value "tan -0 0 = -0.0 0.0 e e"
#guard value "tan -0 -0 = -0.0 -0.0 e e"
#guard value "tan -0 1 = -0.0 0.761594 e l"
#guard value "tan -0 -2 = -0.0 -0.964027 e g"
#guard value "tan -0 inf = -0.0 1.0 e e"
#guard value "tan -0 -inf = -0.0 -1.0 e e"
#guard value "tan -0 nan = -0.0 NaN e e"
#guard value "tan 1 0 = 1.557407 0.0 l e"
#guard value "tan 1 -0 = 1.557407 -0.0 l e"
#guard value "tan 1 1 = 0.2717524 1.083923 l g"
#guard value "tan 1 -2 = 0.0338128 -1.014793 l g"
#guard value "tan 1 inf = 0.0 1.0 e e"
#guard value "tan 1 -inf = 0.0 -1.0 e e"
#guard value "tan 1 nan = NaN NaN e e"
#guard value "tan -2 0 = 2.18504 0.0 l e"
#guard value "tan -2 -0 = 2.18504 -0.0 l e"
#guard value "tan -2 1 = 0.2434583 1.166737 g g"
#guard value "tan -2 -2 = 0.02839294 -1.023836 l l"
#guard value "tan -2 inf = 0.0 1.0 e e"
#guard value "tan -2 -inf = 0.0 -1.0 e e"
#guard value "tan -2 nan = NaN NaN e e"
#guard value "tan inf 0 = NaN 0.0 e e"
#guard value "tan inf -0 = NaN -0.0 e e"
#guard value "tan inf 1 = NaN NaN e e"
#guard value "tan inf -2 = NaN NaN e e"
#guard value "tan inf inf = 0.0 1.0 e e"
#guard value "tan inf -inf = 0.0 -1.0 e e"
#guard value "tan inf nan = NaN NaN e e"
#guard value "tan -inf 0 = NaN 0.0 e e"
#guard value "tan -inf -0 = NaN -0.0 e e"
#guard value "tan -inf 1 = NaN NaN e e"
#guard value "tan -inf -2 = NaN NaN e e"
#guard value "tan -inf inf = -0.0 1.0 e e"
#guard value "tan -inf -inf = -0.0 -1.0 e e"
#guard value "tan -inf nan = NaN NaN e e"
#guard value "tan nan 0 = NaN 0.0 e e"
#guard value "tan nan -0 = NaN -0.0 e e"
#guard value "tan nan 1 = NaN NaN e e"
#guard value "tan nan -2 = NaN NaN e e"
#guard value "tan nan inf = 0.0 1.0 e e"
#guard value "tan nan -inf = 0.0 -1.0 e e"
#guard value "tan nan nan = NaN NaN e e"
#guard (AzComplexFloat.tanPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN

/-! ## Huge and tiny parts -/

#guard value "tanh 1@900000000 1 = 1.0 0.0 l l"
#guard value "tanh -1@900000000 1 = -1.0 0.0 g l"
#guard value "tanh 1@900000000 2 = 1.0 -0.0 l g"
#guard value "tan 1 -1@900000000 = 0.0 -1.0 l g"
#guard value "tanh 700000000 3 = 1.0 -0.0 g g"
#guard value "tanh 1@-1000000000 1@-1000000000 = 2.1678e-301029996 2.1678e-301029996 l g"
#guard value "tanh 1@-1073741824 3@-1073741824 = 2.382565e-323228497 7.147695e-323228497 l l"
#guard value "tanh 1@45 1@-900000000 = 1.0 0.0 g l"
#guard value "tan 1@40 1@60 = 0.0 1.0 l g"
