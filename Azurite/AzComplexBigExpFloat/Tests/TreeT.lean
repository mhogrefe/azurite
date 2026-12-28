/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.TreeT
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex tree function on `AzComplexBigExpFloat`

Both sides of the cut and tiny numbers with exponents `±10^22`, special values, and Gaussian rationals.
The finite values agreed with mpmath, as did 700 results for random numbers, precisions and rounding modes (2026-12-28).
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

/-- `O T k a b p p' m m' = x y s t`: `O` is `tre` for `T_k(z)`, with `z = a + bi`, `p` and `p'` bits and the modes `m` and `m'`; `x` and `y`
are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  `T` is `b` for a float and `q` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | [O, T, k, a, b, p, p', m, m'] =>
      let z : AzComplexBigExpFloat := if T == "b" then ⟨f a, f b⟩ else AzComplexBigExpFloat.nan
      let w : AzGaussianRat := if T == "b" then 0 else .ofParts (q a) (q b)
      let t := match O, T with
        | "tre", "b" => AzComplexBigExpFloat.treeTPrecRound z (AzInt.ofInt k.toInt!) p.toNat! p'.toNat! (md m) (md m')
        | "tre", _ => AzComplexBigExpFloat.treeTGaussianRatPrecRound w (AzInt.ofInt k.toInt!) p.toNat! p'.toNat! (md m) (md m')
        | _, _ => (AzComplexBigExpFloat.nan, .eq, .eq)
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "tre b 0 1@-2 0 53 53 N N = 13185841727730620416@-1:53 0 l e"
#guard value "tre b 0 1 0 53 53 N N = 11736980916592564224@-1:53 -12333822375259703296@1:53 l l"
#guard value "tre b -1 1@-2 0 53 53 F C = 9930308289154154496@2:53 0 l e"
#guard value "tre b 1 1@-2 0 53 53 N N = 16093549583236280320@2:53 -17095645808151064576@3:53 l g"
#guard value "tre b 0 1 2 53 53 D U = -11568356798051065856@0:53 9375119774530652160@1:53 g g"
#guard value "tre b 3 -5 7@-2 53 20 N C = 10707247067615711232@1:53 -9726842809259917312@5:20 g g"
#guard value "tre b -4 -1 0 53 53 N N = 14586544922489407488@2:53 13505176950789382144@5:53 l g"
#guard value "tre b 0 0 1@-10000000000000000000000 53 53 U N = -9223372036854775808@-19999999999999999999999:53 9223372036854775808@-9999999999999999999999:53 l g"
#guard value "tre b 0 -1@-10000 -1@-10000000000000000000000 1 1 U C = -9223372036854775808@-9999:1 -9223372036854775808@-10000000000000000000000:1 l g"
#guard value "tre b 0 1@-10000000000000000000000 1@-10000000000000000000000 20 20 F N = 18446726481523507200@-10000000000000000000000:20 9223372036854775808@-9999999999999999999999:20 l l"
#guard value "tre b 0 0 0 5 5 N N = 0 0 e e"
#guard value "tre b 2 0 0 53 53 N N = Infinity -10866029187115683840@4:53 e g"
#guard value "tre b 0 inf 0 53 53 N N = -Infinity -14488038916154245120@2:53 e g"
#guard value "tre b 1 -inf 2 53 53 N N = -Infinity -14488038916154245120@3:53 e g"
#guard value "tre b 1 1 inf 53 53 N N = -Infinity -10866029187115683840@3:53 e g"
#guard value "tre b 0 nan 1 5 5 N N = NaN NaN e e"
#guard value "tre b 0 inf nan 5 5 N N = -Infinity NaN e e"
#guard value "tre q 0 1/3 0 53 53 N N = 11419665122359304192@0:53 0 l e"
#guard value "tre q 0 -2/7 5/3 53 53 N N = -11768515954075869184@0:53 11538348140527964160@0:53 g g"
#guard value "tre q -1 1/10 0 53 53 N N = 16496702159140540416@2:53 0 l e"
#guard value "tre q 5 2/3 -1/9 53 53 F U = 17922177683212251136@2:53 -9426083072400781312@6:53 l l"
