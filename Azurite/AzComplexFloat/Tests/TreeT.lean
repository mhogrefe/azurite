/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.TreeT
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex tree function on `AzComplexFloat`

Signs of zeros, special values, and results at the ends of the exponent range.
The finite values agreed with mpmath, as did 700 results for random numbers, precisions and rounding modes (2026-12-28).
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

/-- `O T k a b p p' m m' = x y s t`: `O` is `tre` for `T_k(z)`, with `z = a + bi`, `p` and `p'` bits and the modes `m` and `m'`; `x` and `y`
are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  `T` is `f` for a float and `r` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | [O, T, k, a, b, p, p', m, m'] =>
      let z : AzComplexFloat := if T == "f" then ⟨f a, f b⟩ else AzComplexFloat.nan
      let w : AzGaussianRat := if T == "f" then 0 else .ofParts (q a) (q b)
      let t := match O, T with
        | "tre", "f" => AzComplexFloat.treeTPrecRound z (AzInt.ofInt k.toInt!) p.toNat! p'.toNat! (md m) (md m')
        | "tre", _ => AzComplexFloat.treeTGaussianRatPrecRound w (AzInt.ofInt k.toInt!) p.toNat! p'.toNat! (md m) (md m')
        | _, _ => (AzComplexFloat.nan, .eq, .eq)
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "tre f 0 1@-2 0 53 53 N N = 0.3574029561813889 0.0 l e"
#guard value "tre f 0 1@-2 -0 53 53 N N = 0.3574029561813889 -0.0 l e"
#guard value "tre f 0 1 0 53 53 F C = 0.31813150520476413 1.3372357014306895 l g"
#guard value "tre f 0 1 -0 53 53 F C = 0.31813150520476413 -1.3372357014306893 l g"
#guard value "tre f 1 1 0 53 53 N N = 0.31813150520476413 -1.3372357014306895 l l"
#guard value "tre f -1 1 -0 53 53 N N = 0.31813150520476413 1.3372357014306895 l g"
#guard value "tre f 0 -0 0 5 5 N N = -0.0 0.0 e e"
#guard value "tre f 0 0 -0 5 5 N N = 0.0 -0.0 e e"
#guard value "tre f 1 0 0 53 53 N N = Infinity -0.0 e e"
#guard value "tre f 1 -0 0 53 53 N N = Infinity -3.141592653589793 e g"
#guard value "tre f -2 -0 -0 53 53 N N = Infinity 9.42477796076938 e l"
#guard value "tre f 0 1@-10000 1@-100000000 53 53 N N = 5.012372749206452e-3011 2.7139502389176927e-30103000 l l"
#guard value "tre f 0 -inf 1 5 5 N N = -Infinity 0.0 e e"
#guard value "tre f 0 inf 1 53 53 N N = -Infinity 3.141592653589793 e l"
#guard value "tre f 0 inf -1 53 53 N N = -Infinity -3.141592653589793 e g"
#guard value "tre f 3 -inf inf 53 53 N N = -Infinity -18.06415775814131 e g"
#guard value "tre f 0 nan inf 5 5 N N = -Infinity NaN e e"
#guard value "tre f 0 1 nan 5 5 N N = NaN NaN e e"
#guard value "tre r 0 0 0 5 5 N N = 0.0 0.0 e e"
#guard value "tre r 0 1 0 53 53 N N = 0.31813150520476413 -1.3372357014306895 l l"
#guard value "tre r 1 1/7 -3 53 53 D U = 0.733858428630689 -6.21320031698276 l l"
