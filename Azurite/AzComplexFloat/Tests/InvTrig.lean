/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.InvTrig
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `asin z`, `acos z` and `atan z` on `AzComplexFloat`

All 49 combinations of `0`, `−0`, `1`, `−2`, `∞`, `−∞` and `NaN` for the three functions, with the special values, the signs of zeros and
the comparisons.  They agreed with Python's `cmath`, which follows C99 Annex G, where that specifies a sign (2026-12-27).  Then
arguments with huge and tiny parts, with overflow and underflow, and Gaussian rationals.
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
  | "asin" => AzComplexFloat.asinPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
  | "acos" => AzComplexFloat.acosPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest
  | _ => AzComplexFloat.atanPrecRound ⟨f a, f b⟩ 20 20 .Nearest .Nearest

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

#guard value "asin 0 0 = 0.0 0.0 e e"
#guard value "asin 0 -0 = 0.0 -0.0 e e"
#guard value "asin 0 1 = 0.0 0.881373 e l"
#guard value "asin 0 -2 = 0.0 -1.443636 e l"
#guard value "asin 0 inf = 0.0 Infinity e e"
#guard value "asin 0 -inf = 0.0 -Infinity e e"
#guard value "asin 0 nan = 0.0 NaN e e"
#guard value "asin -0 0 = -0.0 0.0 e e"
#guard value "asin -0 -0 = -0.0 -0.0 e e"
#guard value "asin -0 1 = -0.0 0.881373 e l"
#guard value "asin -0 -2 = -0.0 -1.443636 e l"
#guard value "asin -0 inf = -0.0 Infinity e e"
#guard value "asin -0 -inf = -0.0 -Infinity e e"
#guard value "asin -0 nan = -0.0 NaN e e"
#guard value "asin 1 0 = 1.570797 0.0 g e"
#guard value "asin 1 -0 = 1.570797 -0.0 g e"
#guard value "asin 1 1 = 0.66624 1.061275 g g"
#guard value "asin 1 -2 = 0.4270787 -1.52857 g g"
#guard value "asin 1 inf = 0.0 Infinity e e"
#guard value "asin 1 -inf = 0.0 -Infinity e e"
#guard value "asin 1 nan = NaN NaN e e"
#guard value "asin -2 0 = -1.570797 1.316957 l l"
#guard value "asin -2 -0 = -1.570797 -1.316957 l g"
#guard value "asin -2 1 = -1.06344 1.46935 l l"
#guard value "asin -2 -2 = -0.75425 -1.734325 l l"
#guard value "asin -2 inf = -0.0 Infinity e e"
#guard value "asin -2 -inf = -0.0 -Infinity e e"
#guard value "asin -2 nan = NaN NaN e e"
#guard value "asin inf 0 = 1.570797 Infinity g e"
#guard value "asin inf -0 = 1.570797 -Infinity g e"
#guard value "asin inf 1 = 1.570797 Infinity g e"
#guard value "asin inf -2 = 1.570797 -Infinity g e"
#guard value "asin inf inf = 0.7853985 Infinity g e"
#guard value "asin inf -inf = 0.7853985 -Infinity g e"
#guard value "asin inf nan = NaN Infinity e e"
#guard value "asin -inf 0 = -1.570797 Infinity l e"
#guard value "asin -inf -0 = -1.570797 -Infinity l e"
#guard value "asin -inf 1 = -1.570797 Infinity l e"
#guard value "asin -inf -2 = -1.570797 -Infinity l e"
#guard value "asin -inf inf = -0.7853985 Infinity l e"
#guard value "asin -inf -inf = -0.7853985 -Infinity l e"
#guard value "asin -inf nan = NaN Infinity e e"
#guard value "asin nan 0 = NaN NaN e e"
#guard value "asin nan -0 = NaN NaN e e"
#guard value "asin nan 1 = NaN NaN e e"
#guard value "asin nan -2 = NaN NaN e e"
#guard value "asin nan inf = NaN Infinity e e"
#guard value "asin nan -inf = NaN -Infinity e e"
#guard value "asin nan nan = NaN NaN e e"
#guard value "acos 0 0 = 1.570797 -0.0 g e"
#guard value "acos 0 -0 = 1.570797 0.0 g e"
#guard value "acos 0 1 = 1.570797 -0.881373 g g"
#guard value "acos 0 -2 = 1.570797 1.443636 g g"
#guard value "acos 0 inf = 1.570797 -Infinity g e"
#guard value "acos 0 -inf = 1.570797 Infinity g e"
#guard value "acos 0 nan = 1.570797 NaN g e"
#guard value "acos -0 0 = 1.570797 -0.0 g e"
#guard value "acos -0 -0 = 1.570797 0.0 g e"
#guard value "acos -0 1 = 1.570797 -0.881373 g g"
#guard value "acos -0 -2 = 1.570797 1.443636 g g"
#guard value "acos -0 inf = 1.570797 -Infinity g e"
#guard value "acos -0 -inf = 1.570797 Infinity g e"
#guard value "acos -0 nan = 1.570797 NaN g e"
#guard value "acos 1 0 = 0.0 -0.0 e e"
#guard value "acos 1 -0 = 0.0 0.0 e e"
#guard value "acos 1 1 = 0.904557 -1.061275 g l"
#guard value "acos 1 -2 = 1.143717 1.52857 l l"
#guard value "acos 1 inf = 1.570797 -Infinity g e"
#guard value "acos 1 -inf = 1.570797 Infinity g e"
#guard value "acos 1 nan = NaN NaN e e"
#guard value "acos -2 0 = 3.141594 -1.316957 g g"
#guard value "acos -2 -0 = 3.141594 1.316957 g l"
#guard value "acos -2 1 = 2.634235 -1.46935 l g"
#guard value "acos -2 -2 = 2.325047 1.734325 g g"
#guard value "acos -2 inf = 1.570797 -Infinity g e"
#guard value "acos -2 -inf = 1.570797 Infinity g e"
#guard value "acos -2 nan = NaN NaN e e"
#guard value "acos inf 0 = 0.0 -Infinity e e"
#guard value "acos inf -0 = 0.0 Infinity e e"
#guard value "acos inf 1 = 0.0 -Infinity e e"
#guard value "acos inf -2 = 0.0 Infinity e e"
#guard value "acos inf inf = 0.7853985 -Infinity g e"
#guard value "acos inf -inf = 0.7853985 Infinity g e"
#guard value "acos inf nan = NaN -Infinity e e"
#guard value "acos -inf 0 = 3.141594 -Infinity g e"
#guard value "acos -inf -0 = 3.141594 Infinity g e"
#guard value "acos -inf 1 = 3.141594 -Infinity g e"
#guard value "acos -inf -2 = 3.141594 Infinity g e"
#guard value "acos -inf inf = 2.356194 -Infinity l e"
#guard value "acos -inf -inf = 2.356194 Infinity l e"
#guard value "acos -inf nan = NaN -Infinity e e"
#guard value "acos nan 0 = NaN NaN e e"
#guard value "acos nan -0 = NaN NaN e e"
#guard value "acos nan 1 = NaN NaN e e"
#guard value "acos nan -2 = NaN NaN e e"
#guard value "acos nan inf = NaN -Infinity e e"
#guard value "acos nan -inf = NaN Infinity e e"
#guard value "acos nan nan = NaN NaN e e"
#guard value "atan 0 0 = 0.0 0.0 e e"
#guard value "atan 0 -0 = 0.0 -0.0 e e"
#guard value "atan 0 1 = 0.0 Infinity e e"
#guard value "atan 0 -2 = 1.570797 -0.549306 g g"
#guard value "atan 0 inf = 1.570797 0.0 g e"
#guard value "atan 0 -inf = 1.570797 -0.0 g e"
#guard value "atan 0 nan = NaN NaN e e"
#guard value "atan -0 0 = -0.0 0.0 e e"
#guard value "atan -0 -0 = -0.0 -0.0 e e"
#guard value "atan -0 1 = -0.0 Infinity e e"
#guard value "atan -0 -2 = -1.570797 -0.549306 l g"
#guard value "atan -0 inf = -1.570797 0.0 l e"
#guard value "atan -0 -inf = -1.570797 -0.0 l e"
#guard value "atan -0 nan = NaN NaN e e"
#guard value "atan 1 0 = 0.7853985 0.0 g e"
#guard value "atan 1 -0 = 0.7853985 -0.0 g e"
#guard value "atan 1 1 = 1.017221 0.4023595 l g"
#guard value "atan 1 -2 = 1.338972 -0.4023595 l l"
#guard value "atan 1 inf = 1.570797 0.0 g e"
#guard value "atan 1 -inf = 1.570797 -0.0 g e"
#guard value "atan 1 nan = NaN NaN e e"
#guard value "atan -2 0 = -1.10715 0.0 l e"
#guard value "atan -2 -0 = -1.10715 -0.0 l e"
#guard value "atan -2 1 = -1.178097 0.1732867 g l"
#guard value "atan -2 -2 = -1.311224 -0.2388778 l g"
#guard value "atan -2 inf = -1.570797 0.0 l e"
#guard value "atan -2 -inf = -1.570797 -0.0 l e"
#guard value "atan -2 nan = NaN NaN e e"
#guard value "atan inf 0 = 1.570797 0.0 g e"
#guard value "atan inf -0 = 1.570797 -0.0 g e"
#guard value "atan inf 1 = 1.570797 0.0 g e"
#guard value "atan inf -2 = 1.570797 -0.0 g e"
#guard value "atan inf inf = 1.570797 0.0 g e"
#guard value "atan inf -inf = 1.570797 -0.0 g e"
#guard value "atan inf nan = 1.570797 0.0 g e"
#guard value "atan -inf 0 = -1.570797 0.0 l e"
#guard value "atan -inf -0 = -1.570797 -0.0 l e"
#guard value "atan -inf 1 = -1.570797 0.0 l e"
#guard value "atan -inf -2 = -1.570797 -0.0 l e"
#guard value "atan -inf inf = -1.570797 0.0 l e"
#guard value "atan -inf -inf = -1.570797 -0.0 l e"
#guard value "atan -inf nan = -1.570797 0.0 l e"
#guard value "atan nan 0 = NaN 0.0 e e"
#guard value "atan nan -0 = NaN -0.0 e e"
#guard value "atan nan 1 = NaN NaN e e"
#guard value "atan nan -2 = NaN NaN e e"
#guard value "atan nan inf = NaN 0.0 e e"
#guard value "atan nan -inf = NaN -0.0 e e"
#guard value "atan nan nan = NaN NaN e e"

/-! ## Huge and tiny parts -/

#guard value "asin 3@-1073741800 1@-1073741822 = 1.199184e-323228489 9.53026e-323228497 l l"
#guard value "acos 1 1@-1073741823 = 6.90299e-161614249 -6.90299e-161614249 l g"
#guard value "atan 1@1073741820 1@1073741821 = 1.570797 1.524842e-323228496 g g"
#guard value "atan 1@1073741820 1@3 = 1.570797 0.0 g l"
#guard value "asin 1@1073741820 -1@1073741821 = 0.463648 -7.44261e8 g g"
#guard value "atan 3@-1073741824 1@-1 = 9.53026e-323228497 0.549306 g l"
#guard value "atan 0 1@1073741822 = 1.570797 9.53026e-323228497 g l"
#guard value "acos 1@1073741822 1@-1073741000 = 0.0 -7.44261e8 l g"

/-! ## Gaussian rationals: exact zeros are `+0` -/

private def rat (fn a b : String) : String :=
  let w := AzGaussianRat.ofParts (q a) (q b)
  let t := match fn with
    | "asin" => AzComplexFloat.asinGaussianRatPrecRound w 20 20 .Nearest .Nearest
    | "acos" => AzComplexFloat.acosGaussianRatPrecRound w 20 20 .Nearest .Nearest
    | _ => AzComplexFloat.atanGaussianRatPrecRound w 20 20 .Nearest .Nearest
  s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}"

#guard rat "asin" "0" "0" == "0.0 0.0 e e"
#guard rat "acos" "0" "0" == "1.570797 0.0 g e"
#guard rat "atan" "0" "-1" == "0.0 -Infinity e e"
#guard rat "asin" "-2" "0" == "-1.570797 1.316957 l l"
#guard rat "acos" "3" "0" == "0.0 -1.762747 e g"
#guard rat "atan" "1/3" "-2/7" == "0.3451505 -0.2608995 l g"
