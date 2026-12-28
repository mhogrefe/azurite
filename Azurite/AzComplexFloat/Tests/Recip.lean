/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Recip
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the reciprocal and the reciprocal square root on `AzComplexFloat`

Signs of zeros, special values, and results at the ends of the exponent range.
The finite values agreed with mpmath, as did 1,400 results for random numbers, precisions and rounding modes (2026-12-28).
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

/-- `O T a b p p' m m' = x y s t`: `O` is `rec` for `1/z` and `rsq` for `1/√z`, with `z = a + bi`, `p` and `p'` bits and the modes `m` and `m'`; `x` and `y`
are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  `T` is `f` for a float and `r` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | [O, T, a, b, p, p', m, m'] =>
      let z : AzComplexFloat := if T == "f" then ⟨f a, f b⟩ else AzComplexFloat.nan
      let w : AzGaussianRat := if T == "f" then 0 else .ofParts (q a) (q b)
      let t := match O, T with
        | "rec", "f" => AzComplexFloat.recipPrecRound z p.toNat! p'.toNat! (md m) (md m')
        | "rsq", "f" => AzComplexFloat.rsqrtPrecRound z p.toNat! p'.toNat! (md m) (md m')
        | "rsq", _ => AzComplexFloat.rsqrtGaussianRatPrecRound w p.toNat! p'.toNat! (md m) (md m')
        | _, _ => (AzComplexFloat.nan, .eq, .eq)
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "rec f 0 0 5 5 N N = Infinity NaN e e"
#guard value "rec f -0 -0 5 5 N N = -Infinity NaN e e"
#guard value "rec f 2 0 5 5 N N = 0.5 -0.0 e e"
#guard value "rec f 2 -0 5 5 F F = 0.5 0.0 e e"
#guard value "rec f -0 2 5 5 N N = -0.0 -0.5 e e"
#guard value "rec f 0 -2 5 5 F F = 0.0 0.5 e e"
#guard value "rec f 3 -4 53 53 N N = 0.12 0.16 l g"
#guard value "rec f inf -1 5 5 N N = 0.0 0.0 e e"
#guard value "rec f -3 inf 5 5 N N = -0.0 -0.0 e e"
#guard value "rec f -inf -inf 5 5 N N = -0.0 0.0 e e"
#guard value "rec f nan 1 5 5 N N = NaN NaN e e"
#guard value "rec f 1@1073741820 1@1073741820 53 53 N U = 1.906051923910361e-323228496 -1.906051923910361e-323228496 e e"
#guard value "rec f 1@-1073741824 0 53 53 N N = Infinity -0.0 g e"
#guard value "rsq f 4 0 5 5 N N = 0.5 -0.0 e e"
#guard value "rsq f 4 -0 5 5 N N = 0.5 0.0 e e"
#guard value "rsq f -1 0 5 5 N N = 0.0 -1.0 e e"
#guard value "rsq f -1 -0 5 5 N N = 0.0 1.0 e e"
#guard value "rsq f 0 0 5 5 N N = Infinity -0.0 e e"
#guard value "rsq f -0 0 5 5 N N = 0.0 -Infinity e e"
#guard value "rsq f -0 -0 5 5 N N = 0.0 Infinity e e"
#guard value "rsq f inf 1 5 5 N N = 0.0 -0.0 e e"
#guard value "rsq f -inf -1 5 5 N N = 0.0 0.0 e e"
#guard value "rsq f -inf nan 5 5 N N = 0.0 0.0 e e"
#guard value "rsq f 1 nan 5 5 N N = NaN NaN e e"
#guard value "rsq f 1 -2 53 53 F C = 0.568864481005783 0.351577584254143 l g"
#guard value "rsq r -1 0 5 5 N N = 0.0 -1.0 e e"
#guard value "rsq r 0 0 5 5 N N = Infinity 0.0 e e"
#guard value "rsq r 2/3 1 53 53 D U = 0.8042352752386285 -0.4304136573108375 l l"
