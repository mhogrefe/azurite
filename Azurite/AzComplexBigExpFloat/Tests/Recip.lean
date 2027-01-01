/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.Recip
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the reciprocal and the reciprocal square root on `AzComplexBigExpFloat`

Exact values and values next to them with exponents `±10^22`, special values, and Gaussian rationals.
The finite values agreed with mpmath, as did 1,400 results for random numbers, precisions and rounding modes (2026-12-28).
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

/-- `O T a b p p' m m' = x y s t`: `O` is `rec` for `1/z` and `rsq` for `1/√z`, with `z = a + bi`, `p` and `p'` bits and the modes `m` and `m'`; `x` and `y`
are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  `T` is `b` for a float and `q` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | [O, T, a, b, p, p', m, m'] =>
      let z : AzComplexBigExpFloat := if T == "b" then ⟨f a, f b⟩ else AzComplexBigExpFloat.nan
      let w : AzGaussianRat := if T == "b" then 0 else .ofParts (q a) (q b)
      let t := match O, T with
        | "rec", "b" => AzComplexBigExpFloat.recipPrecRound z p.toNat! p'.toNat! (md m) (md m')
        | "rsq", "b" => AzComplexBigExpFloat.rsqrtPrecRound z p.toNat! p'.toNat! (md m) (md m')
        | "rsq", _ => AzComplexBigExpFloat.rsqrtGaussianRatPrecRound w p.toNat! p'.toNat! (md m) (md m')
        | _, _ => (AzComplexBigExpFloat.nan, .eq, .eq)
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "rec b 3 4 53 53 N N = 17708874310761168896@-3:53 -11805916207174113280@-2:53 l l"
#guard value "rec b 1 1 5 5 N N = 9223372036854775808@0:5 -9223372036854775808@0:5 e e"
#guard value "rec b 0 -4 5 5 N N = 0 9223372036854775808@-1:5 e e"
#guard value "rec b 1 1@-10000000000000000000000 53 53 N F = 9223372036854775808@1:53 -9223372036854775808@-9999999999999999999999:53 g l"
#guard value "rec b -7@10000000000000000000000 3 53 53 U D = -10540996613548316672@-10000000000000000000002:53 -18070279908939968512@-20000000000000000000004:53 l g"
#guard value "rec b 0 0 5 5 N N = NaN NaN e e"
#guard value "rec b inf nan 5 5 N N = 0 0 e e"
#guard value "rec b 1 nan 5 5 N N = NaN NaN e e"
#guard value "rsq b 4 0 5 5 N N = 9223372036854775808@0:5 0 e e"
#guard value "rsq b -4 0 5 5 N N = 0 -9223372036854775808@0:5 e e"
#guard value "rsq b 0 2 5 5 N N = 9223372036854775808@0:5 -9223372036854775808@0:5 e e"
#guard value "rsq b 3 4 53 53 N N = 14757395258967642112@-1:53 -14757395258967642112@-2:53 g l"
#guard value "rsq b -7 24 53 53 F C = 17708874310761168896@-3:53 -11805916207174111232@-2:53 l g"
#guard value "rsq b 1 1 53 53 N N = 14331035423661365248@0:53 -11872218470659581952@-1:53 g g"
#guard value "rsq b 4 1@-10000000000000000000000 53 53 N N = 9223372036854775808@0:53 -9223372036854775808@-10000000000000000000003:53 g l"
#guard value "rsq b 4 1@-10000000000000000000000 53 53 F U = 18446744073709549568@-1:53 -9223372036854775808@-10000000000000000000003:53 l l"
#guard value "rsq b 1@-10000000000000000000000 2 20 20 C C = 9223389629040820224@0:20 -18446726481523507200@-1:20 g g"
#guard value "rsq b 0 0 5 5 N N = NaN NaN e e"
#guard value "rsq b inf 1 5 5 N N = 0 0 e e"
#guard value "rsq b nan 1 5 5 N N = NaN NaN e e"
#guard value "rsq q 4/9 0 53 53 N N = 13835058055282163712@1:53 0 e e"
#guard value "rsq q -9 0 5 5 N N = 0 -12105675798371893248@-1:5 e g"
#guard value "rsq q 1/3 -2/7 53 53 N N = 13055521963592040448@1:53 9659103803785422848@0:53 l g"
