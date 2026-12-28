/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.LogBase
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex logarithms in a base on `AzComplexBigExpFloat`

All kinds of bases, exact values (`log₅ |3 + 4i| = 1`), values next to them with exponents `±10^22` (`log₁₀ |10 + 2^(−10^22) i|`), special values, and
Gaussian rationals.  The values agreed with mpmath, as did 2,960 results for random numbers, bases, precisions and rounding modes (2026-12-27).
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzBigExpFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan
  | _ => match s.splitOn "@" with
    | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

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

/-- The significand `m` and the exponent `e` of `m · 2^(e − size m)`, and the precision. -/
private def ex : AzBigExpFloat → String
  | .finite s e q m _ => s!"{if s then "" else "-"}{m.toNat}@{e.toInt}:{q}"
  | .zero => "0"
  | x => s!"{x}"

open AzComplexBigExpFloat in
/-- A base: `n` for a natural number, `k` for the exponent of a power of two, `f` for a float and `r` for a rational number. -/
private def base (k b : String) : LogBaseKind := match k with
  | "n" => .nat (UInt64.ofNat b.toNat!) | "k" => .pow2 (AzInt.ofInt b.toInt!) | "f" => .float (f b) | _ => .rat (q b)

open AzComplexBigExpFloat in
/-- `F T K B a b p p' m m' = x y s t`: the parts of `log_B (a + bi)`, or `log_B (1 + a + bi)` if `F` is `p1`, for a base of the kind `K`, with `p` and
`p'` bits and the modes `m` and `m'`, and the comparisons with the exact values (`e`, `l` or `g`); `T` is `b` for a float and `q` for a Gaussian
rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [F, T, K, B, a, b, p, p', m, m'] =>
      let B := base K B
      let t := if T == "b" then logIn B (F == "p1") ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
        else
          let w : AzGaussianRat := .ofParts (q a) (q b)
          let z := if F == "p1" then 1 + w else w
          logInRat B z p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## `log_β z` -/

#guard value "ln b n 2 3 4 53 53 N N = 10708003330985789440@2:53 12339065963906859008@1:53 l l"
#guard value "ln b n 10 1 1 53 53 N N = 11106046577046714368@-2:53 12584150709770717184@-1:53 g g"
#guard value "ln b n 10 -1 0 53 53 N N = 0 12584150709770717184@1:53 e g"
#guard value "ln b n 5 3 4 53 53 N N = 9223372036854775808@1:53 10628292918351921152@0:53 e g"
#guard value "ln b n 25 -15 20 20 53 F C = 9223372036854775808@1:20 12689702964555655168@0:53 e g"
#guard value "ln b n 8 0 4 53 53 N N = 12297829382473033728@0:53 13934547931028027392@0:53 l l"
#guard value "ln b n 10 0 -100 53 53 N N = 9223372036854775808@2:53 -12584150709770717184@0:53 e l"
#guard value "ln b n 10 0 0 20 20 N N = -Infinity 0 e e"
#guard value "ln b k -1 0 0 20 20 N N = Infinity 0 e e"
#guard value "ln b k 3 1 2 53 53 N N = 14277337774647719936@-1:53 9821525943059075072@0:53 l l"
#guard value "ln b k -2 3 -1 53 53 N N = -15319689349413177344@0:53 17125511865270366208@-2:53 g g"
#guard value "ln b f 5@-1 2 1 53 53 N N = 16200583635977852928@0:53 9334143068468664320@0:53 g g"
#guard value "ln b f 1@10000000000000000000000 3 1 53 53 N N = 14469037502328774656@-72:53 16174588646907838464@-74:53 g l"
#guard value "ln b f 0 3 1 20 20 N N = 0 0 e e"
#guard value "ln b f inf 3 1 20 20 N N = 0 0 e e"
#guard value "ln b f 1 3 1 20 20 N N = NaN NaN e e"
#guard value "ln b f -2 3 1 20 20 N N = NaN NaN e e"
#guard value "ln b n 1 3 1 20 20 N N = NaN NaN e e"
#guard value "ln b r 1/3 1 -1 53 53 N N = -11638599692621309952@-1:53 13187581338379763712@0:53 g l"
#guard value "ln b r 9/4 3@-1 0 53 53 N N = 9223372036854775808@0:53 0 e e"
#guard value "ln b n 10 10 1@-10000000000000000000000 53 53 N N = 9223372036854775808@1:53 12818110656469712896@-10000000000000000000004:53 l l"
#guard value "ln b n 10 10 1@-10000000000000000000000 53 53 C C = 9223372036854777856@1:53 12818110656469714944@-10000000000000000000004:53 g g"
#guard value "ln b n 100 -10 1@-10000000000000000000000 2 20 U D = 13835058055282163712@0:2 12584148074407919616@0:20 g l"
#guard value "ln b n 7 1@10000000000000000000000 1 53 53 N N = 13914343246407116800@72:53 9479751201598361600@-10000000000000000000000:53 g g"
#guard value "ln b n 2 inf 1 20 20 N N = Infinity 0 e e"
#guard value "ln b n 2 -inf inf 20 20 N N = Infinity 15676361799807008768@2:20 e l"
#guard value "ln b k -1 inf nan 20 20 N N = -Infinity NaN e e"
#guard value "ln b n 2 nan 1 20 20 N N = NaN NaN e e"
#guard value "ln q n 10 3/7 -2/5 53 53 N N = -17113191787893583872@-2:53 -12031864771219810304@-1:53 g g"
#guard value "ln q n 5 9/5 12/5 53 53 N N = 12591861772811778048@0:53 10628292918351921152@0:53 l g"
#guard value "ln q k 1 0 1/8 53 53 N N = -13835058055282163712@2:53 10450910948271022080@2:53 e g"
#guard value "ln q r 1/3 -1/9 0 53 53 N N = 9223372036854775808@2:53 -13187581338379763712@2:53 e g"
#guard value "ln q f 5@-1 1/3 1/7 53 53 N N = -10209941595919026176@1:53 16302544376654970880@-1:53 l g"
#guard value "ln q n 10 0 0 20 20 N N = -Infinity 0 e e"

/-! ## `log_β (1 + z)` -/

#guard value "p1 b n 10 1 1 53 53 N N = 12893720785186195456@-1:53 14857715894449840128@-2:53 g g"
#guard value "p1 b n 2 1@-300 -3@-301 53 53 N N = 13306513097844322304@-299:53 -9979884823383242752@-298:53 l l"
#guard value "p1 b n 10 9 0 53 53 N N = 9223372036854775808@1:53 0 e e"
#guard value "p1 b n 5 2 4 53 53 N N = 9223372036854775808@1:53 10628292918351921152@0:53 e g"
#guard value "p1 b n 2 -1 0 20 20 N N = -Infinity 0 e e"
#guard value "p1 b n 2 -3 0 20 53 N N = 9223372036854775808@1:20 10450910948271022080@3:53 e g"
#guard value "p1 b n 10 99 -1@-10000000000000000000000 53 20 U U = 9223372036854777856@2:53 -10254502837476130816@-10000000000000000000007:20 g l"
#guard value "p1 b n 10 1@-10000000000000000000000 1@-10000000000000000000000 53 53 F F = 16022638320587141120@-10000000000000000000001:53 16022638320587141120@-10000000000000000000001:53 l l"
#guard value "p1 b f 1@-1 1 -1 53 53 N N = -10708003330985789440@1:53 12339065963906859008@0:53 g l"
#guard value "p1 b r 3/2 1@-1 1 53 53 N N = 13405806463939487744@1:53 13375668245445347328@1:53 l l"
#guard value "p1 q n 10 3/7 -2/5 53 53 N N = 12639111333908021248@-2:53 -17497278831723704320@-3:53 g g"
#guard value "p1 q n 5 4/5 12/5 53 53 N N = 12591861772811778048@0:53 10628292918351921152@0:53 l g"
#guard value "p1 q n 10 -1 0 20 20 N N = -Infinity 0 e e"

/-! ## The named functions -/

private def z : AzComplexBigExpFloat := ⟨f "3", f "4"⟩
private def w : AzGaussianRat := .ofParts (q "2/3") (q "-1/7")
/-- A string for a result with 53 bits. -/
private def S (r : Nat → Nat → RoundingMode → RoundingMode → AzComplexBigExpFloat.Rounded) : String :=
  let t := r 53 53 .Nearest .Nearest
  s!"{t.1.re} {t.1.im}"

#guard S (AzComplexBigExpFloat.log2PrecRound z) == "2.321928094887362 1.3378042124509761"
#guard S (AzComplexBigExpFloat.log2P1PrecRound z) == "2.5 1.1330900354567985"
#guard S (AzComplexBigExpFloat.log2GaussianRatPrecRound w) == "-0.5525773730260373 -0.3045433050051779"
#guard S (AzComplexBigExpFloat.log2P1GaussianRatPrecRound w) == "0.7422459167959486 -0.12335806315930027"
#guard S (AzComplexBigExpFloat.log10PrecRound z) == "0.6989700043360189 0.40271919627337316"
#guard S (AzComplexBigExpFloat.log10P1PrecRound z) == "0.752574989159953 0.34109408846046035"
#guard S (AzComplexBigExpFloat.log10GaussianRatPrecRound w) == "-0.16634236420604212 -0.09167666978520321"
#guard S (AzComplexBigExpFloat.log10P1GaussianRatPrecRound w) == "0.22343828511469216 -0.03713447721796128"
#guard S (AzComplexBigExpFloat.logBasePrecRound z 5) == "1.0 0.5761609135944727"
#guard S (AzComplexBigExpFloat.logBaseP1PrecRound z 5) == "1.0766913951834827 0.48799531645779287"
#guard S (AzComplexBigExpFloat.logBaseGaussianRatPrecRound w 5) == "-0.2379821210840911 -0.13115966238392557"
#guard S (AzComplexBigExpFloat.logBaseP1GaussianRatPrecRound w 5) == "0.31966791668970923 -0.05312742605204767"
#guard S (AzComplexBigExpFloat.logBasePow2PrecRound z (AzInt.ofInt 2)) == "1.160964047443681 0.6689021062254881"
#guard S (AzComplexBigExpFloat.logBasePow2P1PrecRound z (AzInt.ofInt 2)) == "1.25 0.5665450177283993"
#guard S (AzComplexBigExpFloat.logBasePow2GaussianRatPrecRound w (AzInt.ofInt 2)) == "-0.27628868651301863 -0.15227165250258895"
#guard S (AzComplexBigExpFloat.logBasePow2P1GaussianRatPrecRound w (AzInt.ofInt 2)) == "0.3711229583979743 -0.061679031579650136"
#guard S (AzComplexBigExpFloat.logBaseFloatPrecRound z (f "5")) == "1.0 0.5761609135944727"
#guard S (AzComplexBigExpFloat.logBaseFloatP1PrecRound z (f "5")) == "1.0766913951834827 0.48799531645779287"
#guard S (AzComplexBigExpFloat.logBaseFloatGaussianRatPrecRound w (f "5")) == "-0.2379821210840911 -0.13115966238392557"
#guard S (AzComplexBigExpFloat.logBaseFloatP1GaussianRatPrecRound w (f "5")) == "0.31966791668970923 -0.05312742605204767"
#guard S (AzComplexBigExpFloat.logBaseRatBasePrecRound z (q "1/5")) == "-1.0 -0.5761609135944727"
#guard S (AzComplexBigExpFloat.logBaseRatBaseP1PrecRound z (q "1/5")) == "-1.0766913951834827 -0.48799531645779287"
#guard S (AzComplexBigExpFloat.logBaseRatBaseGaussianRatPrecRound w (q "1/5")) == "0.2379821210840911 0.13115966238392557"
#guard S (AzComplexBigExpFloat.logBaseRatBaseP1GaussianRatPrecRound w (q "1/5")) == "-0.31966791668970923 0.05312742605204767"
