/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.PowBase
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `u^z` and `u^z − 1` on `AzComplexBigExpFloat`

Values next to short numbers with exponents `±10^22` (`2^(3 + 2^(−10^22) i) − 1`), huge powers, special values, and Gaussian rationals.
The finite values agreed with mpmath, as did 2,100 results for random numbers, precisions and rounding modes (2026-12-28).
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

/-- `O T u a b p p' m m' = x y s t`: `O` is `pow` for `u^z` and `pm1` for `u^z − 1`, with `z = a + bi`, `p` and `p'` bits and the modes `m` and `m'`; `x` and `y`
are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  `T` is `b` for a float and `q` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | [O, T, u, a, b, p, p', m, m'] =>
      let z : AzComplexBigExpFloat := if T == "b" then ⟨f a, f b⟩ else AzComplexBigExpFloat.nan
      let w : AzGaussianRat := if T == "b" then 0 else .ofParts (q a) (q b)
      let t := match O, T with
        | "pow", "b" => AzComplexBigExpFloat.powBasePrecRound (UInt64.ofNat u.toNat!) z p.toNat! p'.toNat! (md m) (md m')
        | "pow", _ => AzComplexBigExpFloat.powBaseGaussianRatPrecRound (UInt64.ofNat u.toNat!) w p.toNat! p'.toNat! (md m) (md m')
        | "pm1", "b" => AzComplexBigExpFloat.powBaseM1PrecRound (UInt64.ofNat u.toNat!) z p.toNat! p'.toNat! (md m) (md m')
        | "pm1", _ => AzComplexBigExpFloat.powBaseM1GaussianRatPrecRound (UInt64.ofNat u.toNat!) w p.toNat! p'.toNat! (md m) (md m')
        | _, _ => (AzComplexBigExpFloat.nan, .eq, .eq)
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "pow b 2 1 1 53 53 N N = 14189953145002698752@1:53 11786755137168433152@1:53 l l"
#guard value "pow b 10 -1 3@-1 20 53 F C = -14043648605210804224@-3:20 -18135888807309201408@-5:53 l g"
#guard value "pow b 2 -5@-1 0 53 53 N N = 13043817825332783104@-2:53 0 g e"
#guard value "pow b 7 3 1@-300 53 53 D U = 12357877377504638976@9:53 12023659504833671168@-290:53 l g"
#guard value "pow b 3 -1@40 1@-10000 53 53 N N = 10319401112349468672@-1742684699131:53 11337020873722484736@-1742684709131:53 g l"
#guard value "pow b 10 2 -1@-10000000000000000000000 53 53 F N = 14411518807585585152@7:53 -16591874186874949632@-9999999999999999999992:53 l l"
#guard value "pow b 1 5 7 53 53 N N = 9223372036854775808@1:53 0 e e"
#guard value "pow b 18446744073709551615 1@-1 1 53 53 N N = 17136837007507105792@32:53 13654476818841995264@31:53 l l"
#guard value "pow b 2 -inf 1 5 5 N N = 0 0 e e"
#guard value "pow b 2 inf 1 5 5 N N = Infinity Infinity e e"
#guard value "pow b 2 inf 0 5 5 N N = Infinity 0 e e"
#guard value "pow b 2 nan 0 5 5 N N = NaN 0 e e"
#guard value "pow b 0 1 2 5 5 N N = 0 0 e e"
#guard value "pow b 0 0 0 5 5 N N = 9223372036854775808@1:5 0 e e"
#guard value "pow b 0 -1 0 5 5 N N = NaN NaN e e"
#guard value "pow q 10 1/3 -2/7 53 53 N N = 15723831946103371776@1:53 -12150054221055461376@1:53 l g"
#guard value "pow q 2 -3/2 0 53 53 N N = 13043817825332783104@-1:53 0 g e"
#guard value "pow q 0 1/2 1 5 5 N N = 0 0 e e"
#guard value "pm1 b 2 1 1 53 53 N N = 9933162216295845888@0:53 11786755137168433152@1:53 l l"
#guard value "pm1 b 10 -1 3@-1 20 53 F C = -10101116567354867712@1:20 -18135888807309201408@-5:53 l g"
#guard value "pm1 b 2 3 1@-10000000000000000000000 53 53 N N = 16140901064495857664@3:53 12786308645202655232@-9999999999999999999997:53 g l"
#guard value "pm1 b 2 3 1@-10000000000000000000000 2 1 U D = 9223372036854775808@4:2 9223372036854775808@-9999999999999999999997:1 g l"
#guard value "pm1 b 10 1 -1@-10000000000000000000000 20 20 C F = 10376293541461622784@4:20 -13273515476744404992@-9999999999999999999995:20 g l"
#guard value "pm1 b 2 -1 3@-10000000000000000000000 1 1 F C = -9223372036854775808@1:1 9223372036854775808@-9999999999999999999998:1 l g"
#guard value "pm1 b 2 1@-10000000000000000000000 1@-10000000000000000000000 53 53 N N = 12786308645202655232@-10000000000000000000000:53 12786308645202655232@-10000000000000000000000:53 l l"
#guard value "pm1 b 10 -3@-300 5@-160 53 53 N N = -15928344956865495040@-297:53 13273499349499959296@-156:53 l g"
#guard value "pm1 b 10 -80 1 53 53 F N = -9223372036854777856@1:53 16272715312345864192@-266:53 l g"
#guard value "pm1 b 3 -1@40 100@-10000000000000000000000 2 53 N N = -9223372036854775808@1:2 17714095115191384064@-10000000001742684699125:53 l g"
#guard value "pm1 b 5 0 0 53 53 N N = 0 0 e e"
#guard value "pm1 b 5 2 0 3 3 F N = 13835058055282163712@5:3 0 e e"
#guard value "pm1 b 1 3 4 53 53 N N = 0 0 e e"
#guard value "pm1 b 2 -inf 1 5 5 N N = -9223372036854775808@1:5 0 e e"
#guard value "pm1 b 2 inf 2 5 5 N N = Infinity Infinity e e"
#guard value "pm1 b 2 nan 1 5 5 N N = NaN NaN e e"
#guard value "pm1 b 0 1 2 5 5 N N = -9223372036854775808@1:5 0 e e"
#guard value "pm1 b 0 0 0 5 5 N N = 0 0 e e"
#guard value "pm1 q 10 1/3 -2/7 53 53 N N = 13000919818497191936@0:53 -12150054221055461376@1:53 l g"
#guard value "pm1 q 2 1/999 -1/9999999 53 53 F C = 13110834230309476352@-10:53 -10733378847290144768@-23:53 l g"
#guard value "pm1 q 3 2 0 53 53 N N = 9223372036854775808@4:53 0 e e"
#guard value "pm1 q 1 1/2 1/3 53 53 N N = 0 0 e e"

/-! ## The named functions -/

private def z : AzComplexBigExpFloat := ⟨f "1", f "1"⟩
private def w : AzGaussianRat := .ofParts (q "1/3") (q "-1/2")

#guard AzComplexBigExpFloat.pow2PrecRound z 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBasePrecRound 2 z 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow2GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBaseGaussianRatPrecRound 2 w 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow2M1PrecRound z 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBaseM1PrecRound 2 z 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow2M1GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBaseM1GaussianRatPrecRound 2 w 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow10PrecRound z 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBasePrecRound 10 z 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow10GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBaseGaussianRatPrecRound 10 w 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow10M1PrecRound z 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBaseM1PrecRound 10 z 53 53 .Nearest .Nearest
#guard AzComplexBigExpFloat.pow10M1GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexBigExpFloat.powBaseM1GaussianRatPrecRound 10 w 53 53 .Nearest .Nearest
