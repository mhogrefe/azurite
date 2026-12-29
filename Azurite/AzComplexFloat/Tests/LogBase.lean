/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.LogBase
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex logarithms in a base on `AzComplexFloat`

Signs of zeros, both sides of the cut, infinities and `NaN`s, and the bases `0`, `1`, `∞` and `NaN`, which agreed with a model of the special values for
2,430 combinations (2026-12-27).  Other finite values are tested in `AzComplexBigExpFloat/Tests/LogBase.lean`.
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

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

open AzComplexBigExpFloat in
/-- A base: `n` for a natural number, `k` for the exponent of a power of two, `f` for a float and `r` for a rational number. -/
private def base (k b : String) : LogBaseKind := match k with
  | "n" => .nat (UInt64.ofNat b.toNat!) | "k" => .pow2 (AzInt.ofInt b.toInt!) | "f" => .float (f b).big | _ => .rat (q b)

/-- `F T K B a b p p' m m' = x y s t`: the parts of `log_B (a + bi)`, or `log_B (1 + a + bi)` if `F` is `p1`, for a base of the kind `K`, with `p` and
`p'` bits and the modes `m` and `m'`, and the comparisons with the exact values (`e`, `l` or `g`); `T` is `f` for a float and `r` for a Gaussian
rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [F, T, K, B, a, b, p, p', m, m'] =>
      let B := base K B
      let t := if T == "f" then AzComplexFloat.logIn B (F == "p1") ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
        else
          let w : AzGaussianRat := .ofParts (q a) (q b)
          let z := if F == "p1" then 1 + w else w
          AzComplexFloat.fitC (AzComplexBigExpFloat.logInRat B z p.toNat! p'.toNat! (md m) (md m')) p.toNat! p'.toNat! (md m) (md m') true true
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## `log_β z` -/

#guard value "ln f n 2 -1 0 20 20 F C = 0.0 4.532364 e g"
#guard value "ln f f 1@-1 -1 0 20 20 F C = -0.0 -4.53236 e g"
#guard value "ln f n 2 -1 -0 20 20 F C = 0.0 -4.53236 e g"
#guard value "ln f f 1@-1 -1 -0 20 20 F C = -0.0 4.532364 e g"
#guard value "ln f n 2 1 0 20 20 F C = 0.0 0.0 e e"
#guard value "ln f f 1@-1 1 0 20 20 F C = -0.0 -0.0 e e"
#guard value "ln f n 2 1 -0 20 20 F C = 0.0 -0.0 e e"
#guard value "ln f f 1@-1 1 -0 20 20 F C = -0.0 0.0 e e"
#guard value "ln f n 2 0 1 20 20 F C = 0.0 2.266182 e g"
#guard value "ln f f 1@-1 0 1 20 20 F C = -0.0 -2.26618 e g"
#guard value "ln f n 2 0 -1 20 20 F C = 0.0 -2.26618 e g"
#guard value "ln f f 1@-1 0 -1 20 20 F C = -0.0 2.266182 e g"
#guard value "ln f n 2 0 0 20 20 F C = -Infinity 0.0 e e"
#guard value "ln f f 1@-1 0 0 20 20 F C = Infinity -0.0 e e"
#guard value "ln f n 2 -0 0 20 20 F C = -Infinity 4.532364 e g"
#guard value "ln f f 1@-1 -0 0 20 20 F C = Infinity -4.53236 e g"
#guard value "ln f n 2 -0 -0 20 20 F C = -Infinity -4.53236 e g"
#guard value "ln f f 1@-1 -0 -0 20 20 F C = Infinity 4.532364 e g"
#guard value "ln f n 2 0 -0 20 20 F C = -Infinity -0.0 e e"
#guard value "ln f f 1@-1 0 -0 20 20 F C = Infinity 0.0 e e"
#guard value "ln f n 2 3 4 20 20 F C = 2.321926 1.337805 l g"
#guard value "ln f f 1@-1 3 4 20 20 F C = -2.32193 -1.337803 l g"
#guard value "ln f n 2 -2 -3 20 20 F C = 1.85022 -3.114487 l g"
#guard value "ln f f 1@-1 -2 -3 20 20 F C = -1.850222 3.11449 l g"
#guard value "ln f n 2 inf 0 20 20 F C = Infinity 0.0 e e"
#guard value "ln f f 1@-1 inf 0 20 20 F C = -Infinity -0.0 e e"
#guard value "ln f n 2 -inf -0 20 20 F C = Infinity -4.53236 e g"
#guard value "ln f f 1@-1 -inf -0 20 20 F C = -Infinity 4.532364 e g"
#guard value "ln f n 2 -inf -inf 20 20 F C = Infinity -3.39927 e g"
#guard value "ln f f 1@-1 -inf -inf 20 20 F C = -Infinity 3.399273 e g"
#guard value "ln f n 2 nan inf 20 20 F C = Infinity NaN e e"
#guard value "ln f f 1@-1 nan inf 20 20 F C = -Infinity NaN e e"
#guard value "ln f n 2 nan 0 20 20 F C = NaN NaN e e"
#guard value "ln f f 1@-1 nan 0 20 20 F C = NaN NaN e e"
#guard value "ln f n 2 1 nan 20 20 F C = NaN NaN e e"
#guard value "ln f f 1@-1 1 nan 20 20 F C = NaN NaN e e"
#guard value "ln f f 0 3 -4 20 20 N N = -0.0 0.0 e e"
#guard value "ln f f 0 1 0 20 20 N N = -0.0 -0.0 e e"
#guard value "ln f f 0 0 0 20 20 N N = NaN -0.0 e e"
#guard value "ln f f 0 inf 1 20 20 N N = NaN -0.0 e e"
#guard value "ln f f inf 3 -4 20 20 N N = 0.0 -0.0 e e"
#guard value "ln f f inf 1 0 20 20 N N = 0.0 0.0 e e"
#guard value "ln f f inf 0 0 20 20 N N = NaN 0.0 e e"
#guard value "ln f f inf inf 1 20 20 N N = NaN 0.0 e e"
#guard value "ln f f 1 3 -4 20 20 N N = NaN NaN e e"
#guard value "ln f f 1 1 0 20 20 N N = NaN NaN e e"
#guard value "ln f f 1 0 0 20 20 N N = NaN NaN e e"
#guard value "ln f f 1 inf 1 20 20 N N = NaN NaN e e"
#guard value "ln f f nan 3 -4 20 20 N N = NaN NaN e e"
#guard value "ln f f nan 1 0 20 20 N N = NaN NaN e e"
#guard value "ln f f nan 0 0 20 20 N N = NaN NaN e e"
#guard value "ln f f nan inf 1 20 20 N N = NaN NaN e e"
#guard value "ln f r 0 3 -4 20 20 N N = -0.0 0.0 e e"
#guard value "ln f r 0 1 0 20 20 N N = -0.0 -0.0 e e"
#guard value "ln f r 0 0 0 20 20 N N = NaN -0.0 e e"
#guard value "ln f r 0 inf 1 20 20 N N = NaN -0.0 e e"
#guard value "ln f k 0 3 -4 20 20 N N = NaN NaN e e"
#guard value "ln f k 0 1 0 20 20 N N = NaN NaN e e"
#guard value "ln f k 0 0 0 20 20 N N = NaN NaN e e"
#guard value "ln f k 0 inf 1 20 20 N N = NaN NaN e e"
#guard value "ln r n 2 -1 0 20 20 N N = 0.0 4.532364 e g"
#guard value "ln r r 1/2 1 0 20 20 N N = 0.0 0.0 e e"
#guard value "ln f n 2 1@1073741822 -1@-1073741823 20 20 N N = 1.073742e9 -0.0 g g"

/-! ## `log_β (1 + z)` -/

#guard value "p1 f n 10 0 0 20 20 N N = 0.0 0.0 e e"
#guard value "p1 f k -1 0 0 20 20 N N = -0.0 -0.0 e e"
#guard value "p1 f n 10 -0 0 20 20 N N = -0.0 0.0 e e"
#guard value "p1 f k -1 -0 0 20 20 N N = 0.0 -0.0 e e"
#guard value "p1 f n 10 -0 -0 20 20 N N = -0.0 -0.0 e e"
#guard value "p1 f k -1 -0 -0 20 20 N N = 0.0 0.0 e e"
#guard value "p1 f n 10 -1 0 20 20 N N = -Infinity 0.0 e e"
#guard value "p1 f k -1 -1 0 20 20 N N = Infinity -0.0 e e"
#guard value "p1 f n 10 -1 -0 20 20 N N = -Infinity -0.0 e e"
#guard value "p1 f k -1 -1 -0 20 20 N N = Infinity 0.0 e e"
#guard value "p1 f n 10 -3 0 20 20 N N = 0.30103 1.364376 g l"
#guard value "p1 f k -1 -3 0 20 20 N N = -1.0 -4.532364 e l"
#guard value "p1 f n 10 -3 -0 20 20 N N = 0.30103 -1.364376 g g"
#guard value "p1 f k -1 -3 -0 20 20 N N = -1.0 4.532364 e g"
#guard value "p1 f n 10 -2 0 20 20 N N = 0.0 1.364376 e l"
#guard value "p1 f k -1 -2 0 20 20 N N = 0.0 -4.532364 e l"
#guard value "p1 f n 10 9 1 20 20 N N = 1.002161 0.04328555 g g"
#guard value "p1 f k -1 9 1 20 20 N N = -3.329105 -0.1437914 g g"
#guard value "p1 f n 10 -1 2 20 20 N N = 0.30103 0.682188 g l"
#guard value "p1 f k -1 -1 2 20 20 N N = -1.0 -2.266182 e l"
#guard value "p1 f n 10 inf -1 20 20 N N = Infinity -0.0 e e"
#guard value "p1 f k -1 inf -1 20 20 N N = -Infinity 0.0 e e"
#guard value "p1 f n 10 nan nan 20 20 N N = NaN NaN e e"
#guard value "p1 f k -1 nan nan 20 20 N N = NaN NaN e e"
#guard value "p1 f n 10 1@-1073741823 3@-1073741822 20 20 F C = 0.0 1.241683e-323228496 l g"

/-! ## The named functions -/

private def z : AzComplexFloat := ⟨f "3", f "4"⟩
private def w : AzGaussianRat := .ofParts (q "2/3") (q "-1/7")
/-- A string for a result with 53 bits. -/
private def S (r : Nat → Nat → RoundingMode → RoundingMode → AzComplexFloat.Rounded) : String :=
  let t := r 53 53 .Nearest .Nearest
  s!"{t.1.re} {t.1.im}"

#guard S (AzComplexFloat.log2PrecRound z) == "2.321928094887362 1.3378042124509761"
#guard S (AzComplexFloat.log2P1PrecRound z) == "2.5 1.1330900354567985"
#guard S (AzComplexFloat.log2GaussianRatPrecRound w) == "-0.5525773730260373 -0.3045433050051779"
#guard S (AzComplexFloat.log2P1GaussianRatPrecRound w) == "0.7422459167959486 -0.12335806315930027"
#guard S (AzComplexFloat.log10PrecRound z) == "0.6989700043360189 0.40271919627337316"
#guard S (AzComplexFloat.log10P1PrecRound z) == "0.752574989159953 0.34109408846046035"
#guard S (AzComplexFloat.log10GaussianRatPrecRound w) == "-0.16634236420604212 -0.09167666978520321"
#guard S (AzComplexFloat.log10P1GaussianRatPrecRound w) == "0.22343828511469216 -0.03713447721796128"
#guard S (AzComplexFloat.logBasePrecRound z 5) == "1.0 0.5761609135944727"
#guard S (AzComplexFloat.logBaseP1PrecRound z 5) == "1.0766913951834827 0.48799531645779287"
#guard S (AzComplexFloat.logBaseGaussianRatPrecRound w 5) == "-0.2379821210840911 -0.13115966238392557"
#guard S (AzComplexFloat.logBaseP1GaussianRatPrecRound w 5) == "0.31966791668970923 -0.05312742605204767"
#guard S (AzComplexFloat.logBasePow2PrecRound z (AzInt.ofInt 2)) == "1.160964047443681 0.6689021062254881"
#guard S (AzComplexFloat.logBasePow2P1PrecRound z (AzInt.ofInt 2)) == "1.25 0.5665450177283993"
#guard S (AzComplexFloat.logBasePow2GaussianRatPrecRound w (AzInt.ofInt 2)) == "-0.27628868651301863 -0.15227165250258895"
#guard S (AzComplexFloat.logBasePow2P1GaussianRatPrecRound w (AzInt.ofInt 2)) == "0.3711229583979743 -0.061679031579650136"
#guard S (AzComplexFloat.logBaseFloatPrecRound z (f "5")) == "1.0 0.5761609135944727"
#guard S (AzComplexFloat.logBaseFloatP1PrecRound z (f "5")) == "1.0766913951834827 0.48799531645779287"
#guard S (AzComplexFloat.logBaseFloatGaussianRatPrecRound w (f "5")) == "-0.2379821210840911 -0.13115966238392557"
#guard S (AzComplexFloat.logBaseFloatP1GaussianRatPrecRound w (f "5")) == "0.31966791668970923 -0.05312742605204767"
#guard S (AzComplexFloat.logBaseRatBasePrecRound z (q "1/5")) == "-1.0 -0.5761609135944727"
#guard S (AzComplexFloat.logBaseRatBaseP1PrecRound z (q "1/5")) == "-1.0766913951834827 -0.48799531645779287"
#guard S (AzComplexFloat.logBaseRatBaseGaussianRatPrecRound w (q "1/5")) == "0.2379821210840911 0.13115966238392557"
#guard S (AzComplexFloat.logBaseRatBaseP1GaussianRatPrecRound w (q "1/5")) == "-0.31966791668970923 0.05312742605204767"

/-! ## Zero real parts: the signs of the real functions -/

#guard value "ln f k -1 1 0 20 20 N N = 0.0 -0.0 e e"
#guard value "ln f k -1 0 -1 20 20 F F = 0.0 2.26618 e l"
#guard value "ln f k -3 3@-2 1@-2 20 20 N N = 0.113012 -0.1547294 l l"
#guard value "ln f f inf 1@-1 1@-2 20 20 N N = -0.0 0.0 e e"
#guard value "ln f f inf 3 4 20 20 N N = 0.0 0.0 e e"
#guard value "ln f f inf 0 1 20 20 N N = 0.0 0.0 e e"
#guard value "ln f f 0 1@-1 1@-2 20 20 N N = 0.0 -0.0 e e"
#guard value "ln f f 0 3 4 20 20 F F = -0.0 -0.0 e e"
#guard value "ln f f 0 0 -1 20 20 N N = -0.0 0.0 e e"
#guard value "p1 f f inf -1@-1 1@-2 20 20 N N = -0.0 0.0 e e"
#guard value "p1 f f 0 -1@-1 1@-2 20 20 N N = 0.0 -0.0 e e"
#guard value "p1 f f inf -0 0 20 20 N N = -0.0 0.0 e e"
#guard value "p1 f f inf 0 0 20 20 N N = 0.0 0.0 e e"
#guard value "p1 f f 0 -0 0 20 20 N N = 0.0 -0.0 e e"
#guard value "p1 f f inf -2 0 20 20 N N = 0.0 0.0 e e"
#guard value "p1 f f 0 1 1 20 20 N N = -0.0 -0.0 e e"
#guard value "p1 f f 1@-400000000 -1@-1073741820 0 20 20 F N = 0.0 -0.0 l e"
#guard value "p1 f f 1@-400000000 -1@-1073741820 0 20 20 C N = 2.382565e-323228497 -0.0 g e"
#guard value "p1 f f 1@-400000000 1@-1073741820 0 20 20 C N = -0.0 -0.0 g e"
#guard value "p1 f k -1 -0 0 20 20 N N = 0.0 -0.0 e e"
#guard value "p1 f f 1@-1 -2 0 20 20 N N = -0.0 -4.532364 e l"
