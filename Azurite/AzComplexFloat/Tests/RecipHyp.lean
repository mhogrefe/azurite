/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.RecipHyp
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `sech z`, `csch z` and `coth z` on `AzComplexFloat`

All 49 combinations of `0`, `−0`, `1`, `−2`, `∞`, `−∞` and `NaN` for the three functions, with the special values, the signs of zeros and
the comparisons, which all agreed with a separate model of the table in `AzComplexFloat/RecipHyp.lean` (2026-12-27); arguments with huge and
tiny parts; and Gaussian rationals.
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

/-- `n/d` or `n/d@e`, which is `n/d · 2^e`. -/
private def q (s : String) : AzRat :=
  let (m, e) := match s.splitOn "@" with | [m, e] => (m, e.toInt!) | _ => (s, 0)
  let r : AzRat := match m.splitOn "/" with
    | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
    | _ => (AzInt.ofInt m.toInt!).toAzRat
  if e < 0 then r >>> e.natAbs else r <<< e.natAbs

private def run (fn a b : String) : AzComplexFloat.Rounded := match fn with
  | "sech" => AzComplexFloat.sechPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
  | "csch" => AzComplexFloat.cschPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
  | _ => AzComplexFloat.cothPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of the function at `a + bi` with 20 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Special values and signs of zeros -/

#guard value "sech 0 0 = 1.0 -0.0 e e"
#guard value "sech 0 -0 = 1.0 0.0 e e"
#guard value "sech 0 1 = 1.850815 -0.0 l e"
#guard value "sech 0 -2 = -2.402996 0.0 g e"
#guard value "sech 0 inf = NaN -0.0 e e"
#guard value "sech 0 -inf = NaN 0.0 e e"
#guard value "sech 0 nan = NaN -0.0 e e"
#guard value "sech -0 0 = 1.0 0.0 e e"
#guard value "sech -0 -0 = 1.0 -0.0 e e"
#guard value "sech -0 1 = 1.850815 0.0 l e"
#guard value "sech -0 -2 = -2.402996 -0.0 g e"
#guard value "sech -0 inf = NaN 0.0 e e"
#guard value "sech -0 -inf = NaN -0.0 e e"
#guard value "sech -0 nan = NaN 0.0 e e"
#guard value "sech 1 0 = 0.648054 -0.0 l e"
#guard value "sech 1 -0 = 0.648054 0.0 l e"
#guard value "sech 1 1 = 0.4983373 -0.591084 g g"
#guard value "sech 1 -2 = -0.4131494 0.687528 l g"
#guard value "sech 1 inf = NaN NaN e e"
#guard value "sech 1 -inf = NaN NaN e e"
#guard value "sech 1 nan = NaN NaN e e"
#guard value "sech -2 0 = 0.2658024 0.0 g e"
#guard value "sech -2 -0 = 0.2658024 -0.0 g e"
#guard value "sech -2 1 = 0.1511762 0.2269738 l g"
#guard value "sech -2 -2 = -0.1174752 -0.2474542 l g"
#guard value "sech -2 inf = NaN NaN e e"
#guard value "sech -2 -inf = NaN NaN e e"
#guard value "sech -2 nan = NaN NaN e e"
#guard value "sech inf 0 = 0.0 -0.0 e e"
#guard value "sech inf -0 = 0.0 0.0 e e"
#guard value "sech inf 1 = 0.0 -0.0 e e"
#guard value "sech inf -2 = -0.0 0.0 e e"
#guard value "sech inf inf = 0.0 -0.0 e e"
#guard value "sech inf -inf = 0.0 0.0 e e"
#guard value "sech inf nan = 0.0 -0.0 e e"
#guard value "sech -inf 0 = 0.0 0.0 e e"
#guard value "sech -inf -0 = 0.0 -0.0 e e"
#guard value "sech -inf 1 = 0.0 0.0 e e"
#guard value "sech -inf -2 = -0.0 -0.0 e e"
#guard value "sech -inf inf = 0.0 0.0 e e"
#guard value "sech -inf -inf = 0.0 -0.0 e e"
#guard value "sech -inf nan = 0.0 0.0 e e"
#guard value "sech nan 0 = NaN -0.0 e e"
#guard value "sech nan -0 = NaN 0.0 e e"
#guard value "sech nan 1 = NaN NaN e e"
#guard value "sech nan -2 = NaN NaN e e"
#guard value "sech nan inf = NaN NaN e e"
#guard value "sech nan -inf = NaN NaN e e"
#guard value "sech nan nan = NaN NaN e e"
#guard value "csch 0 0 = Infinity NaN e e"
#guard value "csch 0 -0 = Infinity NaN e e"
#guard value "csch 0 1 = 0.0 -1.188395 e g"
#guard value "csch 0 -2 = -0.0 1.09975 e g"
#guard value "csch 0 inf = 0.0 NaN e e"
#guard value "csch 0 -inf = 0.0 NaN e e"
#guard value "csch 0 nan = 0.0 NaN e e"
#guard value "csch -0 0 = -Infinity NaN e e"
#guard value "csch -0 -0 = -Infinity NaN e e"
#guard value "csch -0 1 = -0.0 -1.188395 e g"
#guard value "csch -0 -2 = 0.0 1.09975 e g"
#guard value "csch -0 inf = -0.0 NaN e e"
#guard value "csch -0 -inf = -0.0 NaN e e"
#guard value "csch -0 nan = -0.0 NaN e e"
#guard value "csch 1 0 = 0.850918 -0.0 l e"
#guard value "csch 1 -0 = 0.850918 0.0 l e"
#guard value "csch 1 1 = 0.303931 -0.621518 g l"
#guard value "csch 1 -2 = -0.2215009 0.635494 g g"
#guard value "csch 1 inf = NaN NaN e e"
#guard value "csch 1 -inf = NaN NaN e e"
#guard value "csch 1 nan = NaN NaN e e"
#guard value "csch -2 0 = -0.2757206 -0.0 l e"
#guard value "csch -2 -0 = -0.2757206 0.0 l e"
#guard value "csch -2 1 = -0.141363 -0.228375 g g"
#guard value "csch -2 -2 = 0.1079546 0.244687 g g"
#guard value "csch -2 inf = NaN NaN e e"
#guard value "csch -2 -inf = NaN NaN e e"
#guard value "csch -2 nan = NaN NaN e e"
#guard value "csch inf 0 = 0.0 -0.0 e e"
#guard value "csch inf -0 = 0.0 0.0 e e"
#guard value "csch inf 1 = 0.0 -0.0 e e"
#guard value "csch inf -2 = -0.0 0.0 e e"
#guard value "csch inf inf = 0.0 -0.0 e e"
#guard value "csch inf -inf = 0.0 0.0 e e"
#guard value "csch inf nan = 0.0 -0.0 e e"
#guard value "csch -inf 0 = -0.0 -0.0 e e"
#guard value "csch -inf -0 = -0.0 0.0 e e"
#guard value "csch -inf 1 = -0.0 -0.0 e e"
#guard value "csch -inf -2 = 0.0 0.0 e e"
#guard value "csch -inf inf = -0.0 -0.0 e e"
#guard value "csch -inf -inf = -0.0 0.0 e e"
#guard value "csch -inf nan = -0.0 -0.0 e e"
#guard value "csch nan 0 = NaN -0.0 e e"
#guard value "csch nan -0 = NaN 0.0 e e"
#guard value "csch nan 1 = NaN NaN e e"
#guard value "csch nan -2 = NaN NaN e e"
#guard value "csch nan inf = NaN NaN e e"
#guard value "csch nan -inf = NaN NaN e e"
#guard value "csch nan nan = NaN NaN e e"
#guard value "coth 0 0 = Infinity NaN e e"
#guard value "coth 0 -0 = Infinity NaN e e"
#guard value "coth 0 1 = 0.0 -0.642093 e l"
#guard value "coth 0 -2 = 0.0 -0.4576573 e g"
#guard value "coth 0 inf = 0.0 NaN e e"
#guard value "coth 0 -inf = 0.0 NaN e e"
#guard value "coth 0 nan = 0.0 NaN e e"
#guard value "coth -0 0 = -Infinity NaN e e"
#guard value "coth -0 -0 = -Infinity NaN e e"
#guard value "coth -0 1 = -0.0 -0.642093 e l"
#guard value "coth -0 -2 = -0.0 -0.4576573 e g"
#guard value "coth -0 inf = -0.0 NaN e e"
#guard value "coth -0 -inf = -0.0 NaN e e"
#guard value "coth -0 nan = -0.0 NaN e e"
#guard value "coth 1 0 = 1.313036 -0.0 g e"
#guard value "coth 1 -0 = 1.313036 0.0 g e"
#guard value "coth 1 1 = 0.868014 -0.2176216 g l"
#guard value "coth 1 -2 = 0.82133 -0.1713836 g l"
#guard value "coth 1 inf = NaN NaN e e"
#guard value "coth 1 -inf = NaN NaN e e"
#guard value "coth 1 nan = NaN NaN e e"
#guard value "coth -2 0 = -1.037315 -0.0 l e"
#guard value "coth -2 -0 = -1.037315 0.0 l e"
#guard value "coth -2 1 = -0.984329 -0.03279775 g g"
#guard value "coth -2 -2 = -0.975968 -0.02706552 g l"
#guard value "coth -2 inf = NaN NaN e e"
#guard value "coth -2 -inf = NaN NaN e e"
#guard value "coth -2 nan = NaN NaN e e"
#guard value "coth inf 0 = 1.0 -0.0 e e"
#guard value "coth inf -0 = 1.0 0.0 e e"
#guard value "coth inf 1 = 1.0 -0.0 e e"
#guard value "coth inf -2 = 1.0 -0.0 e e"
#guard value "coth inf inf = 1.0 -0.0 e e"
#guard value "coth inf -inf = 1.0 0.0 e e"
#guard value "coth inf nan = 1.0 -0.0 e e"
#guard value "coth -inf 0 = -1.0 -0.0 e e"
#guard value "coth -inf -0 = -1.0 0.0 e e"
#guard value "coth -inf 1 = -1.0 -0.0 e e"
#guard value "coth -inf -2 = -1.0 -0.0 e e"
#guard value "coth -inf inf = -1.0 -0.0 e e"
#guard value "coth -inf -inf = -1.0 0.0 e e"
#guard value "coth -inf nan = -1.0 -0.0 e e"
#guard value "coth nan 0 = NaN -0.0 e e"
#guard value "coth nan -0 = NaN 0.0 e e"
#guard value "coth nan 1 = NaN NaN e e"
#guard value "coth nan -2 = NaN NaN e e"
#guard value "coth nan inf = NaN NaN e e"
#guard value "coth nan -inf = NaN NaN e e"
#guard value "coth nan nan = NaN NaN e e"

/-! ## Huge and tiny parts -/

#guard value "sech 1@60 1 = 0.0 -0.0 l g"
#guard value "sech -1@900000000 2 = -0.0 0.0 g l"
#guard value "sech 1@45 3 = -0.0 -0.0 g g"
#guard value "sech 1@-1000000000 1@-1000000000 = 1.0 -0.0 g g"
#guard value "sech 3@-1073741824 1@-1073741824 = 1.0 -0.0 g g"
#guard value "sech 1 1@-900000000 = 0.648054 -3.94232e-270926997 l g"
#guard value "sech 1@-900000000 1 = 1.850815 -2.302407e-270926996 l g"
#guard value "sech 0 -1@-1073741824 = 1.0 0.0 l e"
#guard value "csch 1@60 1 = 0.0 -0.0 l g"
#guard value "csch -1@900000000 2 = 0.0 -0.0 l g"
#guard value "csch 1@45 3 = -0.0 -0.0 g g"
#guard value "csch 1@-1000000000 1@-1000000000 = 2.30649e301029995 -2.30649e301029995 g g"
#guard value "csch 3@-1073741824 1@-1073741824 = 1.259148e323228496 -4.19716e323228495 g l"
#guard value "csch 1 1@-900000000 = 0.850918 -8.92444e-270926997 l g"
#guard value "csch 1@-900000000 1 = 6.09502e-270926997 -1.188395 l g"
#guard value "csch 0 -1@-1073741824 = 0.0 Infinity e g"
#guard value "coth 1@60 1 = 1.0 -0.0 g g"
#guard value "coth -1@900000000 2 = -1.0 0.0 l l"
#guard value "coth 1@45 3 = 1.0 0.0 l l"
#guard value "coth 1@-1000000000 1@-1000000000 = 2.30649e301029995 -2.30649e301029995 l l"
#guard value "coth 3@-1073741824 1@-1073741824 = 1.259148e323228496 -4.19716e323228495 g l"
#guard value "coth 1 1@-900000000 = 1.313036 -5.783526e-270926997 g l"
#guard value "coth 1@-900000000 1 = 1.128077e-270926996 -0.642093 g l"
#guard value "coth 0 -1@-1073741824 = 0.0 Infinity e g"

/-! ## Gaussian rationals: exact zeros are `+0` -/

private def rat (fn a b : String) : String :=
  let w := AzGaussianRat.ofParts (q a) (q b)
  let t := match fn with
    | "sech" => AzComplexFloat.sechGaussianRatPrecRound w 20 20 .Nearest .Nearest
    | "csch" => AzComplexFloat.cschGaussianRatPrecRound w 20 20 .Nearest .Nearest
    | _ => AzComplexFloat.cothGaussianRatPrecRound w 20 20 .Nearest .Nearest
  s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}"

#guard rat "sech" "0" "0" == "1.0 0.0 e e"
#guard rat "csch" "0" "0" == "Infinity NaN e e"
#guard rat "coth" "0" "0" == "Infinity NaN e e"
#guard rat "sech" "-2" "0" == "0.2658024 0.0 g e"
#guard rat "csch" "0" "-2" == "0.0 1.09975 e g"
#guard rat "coth" "1000000000000000000000/7" "1/3" == "1.0 -0.0 l g"
