/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.InvHyp
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `asinh z`, `acosh z` and `atanh z` on `AzComplexFloat`

All combinations of `±0`, `1`, `−2`, `±∞` and `NaN` agreed with the functions of C99 (Python's `cmath`, 2026-12-27) except for `acosh (±0 + NaN i)`,
which is that of C17.  Other finite values are tested in `AzComplexBigExpFloat/Tests/InvHyp.lean`.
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
  | "asinh" => AzComplexFloat.asinhPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
  | "acosh" => AzComplexFloat.acoshPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
  | _ => AzComplexFloat.atanhPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest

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

#guard value "asinh 0 0 = 0.0 0.0 e e"
#guard value "asinh 0 -0 = 0.0 -0.0 e e"
#guard value "asinh 0 1 = 0.0 1.570797 e g"
#guard value "asinh 0 -2 = 1.316957 -1.570797 l l"
#guard value "asinh 0 inf = Infinity 1.570797 e g"
#guard value "asinh 0 -inf = Infinity -1.570797 e l"
#guard value "asinh 0 nan = NaN NaN e e"
#guard value "asinh -0 0 = -0.0 0.0 e e"
#guard value "asinh -0 -0 = -0.0 -0.0 e e"
#guard value "asinh -0 1 = -0.0 1.570797 e g"
#guard value "asinh -0 -2 = -1.316957 -1.570797 g l"
#guard value "asinh -0 inf = -Infinity 1.570797 e g"
#guard value "asinh -0 -inf = -Infinity -1.570797 e l"
#guard value "asinh -0 nan = NaN NaN e e"
#guard value "asinh 1 0 = 0.881373 0.0 l e"
#guard value "asinh 1 -0 = 0.881373 -0.0 l e"
#guard value "asinh 1 1 = 1.061275 0.66624 g g"
#guard value "asinh 1 -2 = 1.46935 -1.06344 l l"
#guard value "asinh 1 inf = Infinity 1.570797 e g"
#guard value "asinh 1 -inf = Infinity -1.570797 e l"
#guard value "asinh 1 nan = NaN NaN e e"
#guard value "asinh -2 0 = -1.443636 0.0 l e"
#guard value "asinh -2 -0 = -1.443636 -0.0 l e"
#guard value "asinh -2 1 = -1.52857 0.4270787 g g"
#guard value "asinh -2 -2 = -1.734325 -0.75425 l l"
#guard value "asinh -2 inf = -Infinity 1.570797 e g"
#guard value "asinh -2 -inf = -Infinity -1.570797 e l"
#guard value "asinh -2 nan = NaN NaN e e"
#guard value "asinh inf 0 = Infinity 0.0 e e"
#guard value "asinh inf -0 = Infinity -0.0 e e"
#guard value "asinh inf 1 = Infinity 0.0 e e"
#guard value "asinh inf -2 = Infinity -0.0 e e"
#guard value "asinh inf inf = Infinity 0.7853985 e g"
#guard value "asinh inf -inf = Infinity -0.7853985 e l"
#guard value "asinh inf nan = Infinity NaN e e"
#guard value "asinh -inf 0 = -Infinity 0.0 e e"
#guard value "asinh -inf -0 = -Infinity -0.0 e e"
#guard value "asinh -inf 1 = -Infinity 0.0 e e"
#guard value "asinh -inf -2 = -Infinity -0.0 e e"
#guard value "asinh -inf inf = -Infinity 0.7853985 e g"
#guard value "asinh -inf -inf = -Infinity -0.7853985 e l"
#guard value "asinh -inf nan = -Infinity NaN e e"
#guard value "asinh nan 0 = NaN 0.0 e e"
#guard value "asinh nan -0 = NaN -0.0 e e"
#guard value "asinh nan 1 = NaN NaN e e"
#guard value "asinh nan -2 = NaN NaN e e"
#guard value "asinh nan inf = Infinity NaN e e"
#guard value "asinh nan -inf = Infinity NaN e e"
#guard value "asinh nan nan = NaN NaN e e"
#guard value "acosh 0 0 = 0.0 1.570797 e g"
#guard value "acosh 0 -0 = 0.0 -1.570797 e l"
#guard value "acosh 0 1 = 0.881373 1.570797 l g"
#guard value "acosh 0 -2 = 1.443636 -1.570797 g l"
#guard value "acosh 0 inf = Infinity 1.570797 e g"
#guard value "acosh 0 -inf = Infinity -1.570797 e l"
#guard value "acosh 0 nan = NaN 1.570797 e g"
#guard value "acosh -0 0 = 0.0 1.570797 e g"
#guard value "acosh -0 -0 = 0.0 -1.570797 e l"
#guard value "acosh -0 1 = 0.881373 1.570797 l g"
#guard value "acosh -0 -2 = 1.443636 -1.570797 g l"
#guard value "acosh -0 inf = Infinity 1.570797 e g"
#guard value "acosh -0 -inf = Infinity -1.570797 e l"
#guard value "acosh -0 nan = NaN 1.570797 e g"
#guard value "acosh 1 0 = 0.0 0.0 e e"
#guard value "acosh 1 -0 = 0.0 -0.0 e e"
#guard value "acosh 1 1 = 1.061275 0.904557 g g"
#guard value "acosh 1 -2 = 1.52857 -1.143717 l g"
#guard value "acosh 1 inf = Infinity 1.570797 e g"
#guard value "acosh 1 -inf = Infinity -1.570797 e l"
#guard value "acosh 1 nan = NaN NaN e e"
#guard value "acosh -2 0 = 1.316957 3.141594 l g"
#guard value "acosh -2 -0 = 1.316957 -3.141594 l l"
#guard value "acosh -2 1 = 1.46935 2.634235 l l"
#guard value "acosh -2 -2 = 1.734325 -2.325047 g l"
#guard value "acosh -2 inf = Infinity 1.570797 e g"
#guard value "acosh -2 -inf = Infinity -1.570797 e l"
#guard value "acosh -2 nan = NaN NaN e e"
#guard value "acosh inf 0 = Infinity 0.0 e e"
#guard value "acosh inf -0 = Infinity -0.0 e e"
#guard value "acosh inf 1 = Infinity 0.0 e e"
#guard value "acosh inf -2 = Infinity -0.0 e e"
#guard value "acosh inf inf = Infinity 0.7853985 e g"
#guard value "acosh inf -inf = Infinity -0.7853985 e l"
#guard value "acosh inf nan = Infinity NaN e e"
#guard value "acosh -inf 0 = Infinity 3.141594 e g"
#guard value "acosh -inf -0 = Infinity -3.141594 e l"
#guard value "acosh -inf 1 = Infinity 3.141594 e g"
#guard value "acosh -inf -2 = Infinity -3.141594 e l"
#guard value "acosh -inf inf = Infinity 2.356194 e l"
#guard value "acosh -inf -inf = Infinity -2.356194 e g"
#guard value "acosh -inf nan = Infinity NaN e e"
#guard value "acosh nan 0 = NaN NaN e e"
#guard value "acosh nan -0 = NaN NaN e e"
#guard value "acosh nan 1 = NaN NaN e e"
#guard value "acosh nan -2 = NaN NaN e e"
#guard value "acosh nan inf = Infinity NaN e e"
#guard value "acosh nan -inf = Infinity NaN e e"
#guard value "acosh nan nan = NaN NaN e e"
#guard value "atanh 0 0 = 0.0 0.0 e e"
#guard value "atanh 0 -0 = 0.0 -0.0 e e"
#guard value "atanh 0 1 = 0.0 0.7853985 e g"
#guard value "atanh 0 -2 = 0.0 -1.10715 e l"
#guard value "atanh 0 inf = 0.0 1.570797 e g"
#guard value "atanh 0 -inf = 0.0 -1.570797 e l"
#guard value "atanh 0 nan = 0.0 NaN e e"
#guard value "atanh -0 0 = -0.0 0.0 e e"
#guard value "atanh -0 -0 = -0.0 -0.0 e e"
#guard value "atanh -0 1 = -0.0 0.7853985 e g"
#guard value "atanh -0 -2 = -0.0 -1.10715 e l"
#guard value "atanh -0 inf = -0.0 1.570797 e g"
#guard value "atanh -0 -inf = -0.0 -1.570797 e l"
#guard value "atanh -0 nan = -0.0 NaN e e"
#guard value "atanh 1 0 = Infinity 0.0 e e"
#guard value "atanh 1 -0 = Infinity -0.0 e e"
#guard value "atanh 1 1 = 0.4023595 1.017221 g l"
#guard value "atanh 1 -2 = 0.1732867 -1.178097 l g"
#guard value "atanh 1 inf = 0.0 1.570797 e g"
#guard value "atanh 1 -inf = 0.0 -1.570797 e l"
#guard value "atanh 1 nan = NaN NaN e e"
#guard value "atanh -2 0 = -0.549306 1.570797 g g"
#guard value "atanh -2 -0 = -0.549306 -1.570797 g l"
#guard value "atanh -2 1 = -0.4023595 1.338972 l l"
#guard value "atanh -2 -2 = -0.2388778 -1.311224 g l"
#guard value "atanh -2 inf = -0.0 1.570797 e g"
#guard value "atanh -2 -inf = -0.0 -1.570797 e l"
#guard value "atanh -2 nan = NaN NaN e e"
#guard value "atanh inf 0 = 0.0 1.570797 e g"
#guard value "atanh inf -0 = 0.0 -1.570797 e l"
#guard value "atanh inf 1 = 0.0 1.570797 e g"
#guard value "atanh inf -2 = 0.0 -1.570797 e l"
#guard value "atanh inf inf = 0.0 1.570797 e g"
#guard value "atanh inf -inf = 0.0 -1.570797 e l"
#guard value "atanh inf nan = 0.0 NaN e e"
#guard value "atanh -inf 0 = -0.0 1.570797 e g"
#guard value "atanh -inf -0 = -0.0 -1.570797 e l"
#guard value "atanh -inf 1 = -0.0 1.570797 e g"
#guard value "atanh -inf -2 = -0.0 -1.570797 e l"
#guard value "atanh -inf inf = -0.0 1.570797 e g"
#guard value "atanh -inf -inf = -0.0 -1.570797 e l"
#guard value "atanh -inf nan = -0.0 NaN e e"
#guard value "atanh nan 0 = NaN NaN e e"
#guard value "atanh nan -0 = NaN NaN e e"
#guard value "atanh nan 1 = NaN NaN e e"
#guard value "atanh nan -2 = NaN NaN e e"
#guard value "atanh nan inf = 0.0 1.570797 e g"
#guard value "atanh nan -inf = 0.0 -1.570797 e l"
#guard value "atanh nan nan = NaN NaN e e"
#guard value "acosh -1 -0 = 0.0 -3.141594 e l"
#guard value "acosh 1@-1 -0 = 0.0 -1.047197 e g"
#guard value "atanh -1 0 = -Infinity 0.0 e e"
#guard value "atanh -1 -0 = -Infinity -0.0 e e"

/-! ## Huge and tiny parts -/

#guard value "asinh 1@-1073741822 3@-1073741800 = 9.53026e-323228497 1.199184e-323228489 l l"
#guard value "acosh 1 1@-1073741823 = 6.90299e-161614249 6.90299e-161614249 l l"
#guard value "acosh 1@1073741822 1@-1073741000 = 7.44261e8 0.0 l l"
#guard value "acosh -1@1073741822 -1@-1073741000 = 7.44261e8 -3.141594 l l"
#guard value "atanh 1@3 1@1073741820 = 0.0 1.570797 l g"
#guard value "atanh 1@-1 3@-1073741824 = 0.549306 9.53026e-323228497 l g"
#guard value "atanh 1@1073741822 0 = 9.53026e-323228497 1.570797 l g"
#guard value "asinh -1@1073741821 1@1073741820 = -7.44261e8 0.463648 g g"

/-! ## Gaussian rationals: exact zeros are `+0` -/

private def rat (fn a b : String) : String :=
  let w := AzGaussianRat.ofParts (q a) (q b)
  let t := match fn with
    | "asinh" => AzComplexFloat.asinhGaussianRatPrecRound w 20 20 .Nearest .Nearest
    | "acosh" => AzComplexFloat.acoshGaussianRatPrecRound w 20 20 .Nearest .Nearest
    | _ => AzComplexFloat.atanhGaussianRatPrecRound w 20 20 .Nearest .Nearest
  s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}"

#guard rat "asinh" "0" "0" == "0.0 0.0 e e"
#guard rat "acosh" "0" "0" == "0.0 1.570797 e g"
#guard rat "acosh" "3" "0" == "1.762747 0.0 l e"
#guard rat "acosh" "-2" "0" == "1.316957 3.141594 l g"
#guard rat "atanh" "-1" "0" == "-Infinity 0.0 e e"
#guard rat "atanh" "2" "0" == "0.549306 1.570797 l g"
#guard rat "asinh" "0" "2" == "1.316957 1.570797 l g"
#guard rat "atanh" "-2/7" "1/3" == "-0.2608995 0.3451505 g l"
