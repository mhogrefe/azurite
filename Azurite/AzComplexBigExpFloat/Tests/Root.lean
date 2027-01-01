/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Root
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the principal root `z^(1/n)` on `AzComplexBigExpFloat`

Exact and rounded roots, enormous exponents, and special values.  The finite values were checked against mpmath (2026-12-27).
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzBigExpFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan
  | _ => match s.splitOn "@" with
    | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

/-- `a b n p m = x y c d`: the principal root `z^(1/n)` with `p` bits and the rounding mode `m` for both parts, and the comparisons with
the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, n, p, m] =>
      let n := AzInt.ofInt n.toInt!
      let t := AzComplexBigExpFloat.rootPrecRound ⟨f a, f b⟩ n p.toNat! p.toNat! (md m) (md m)
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-- The same for a Gaussian rational. -/
private def rational (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, n, p, m] =>
      let n := AzInt.ofInt n.toInt!
      let t := AzComplexBigExpFloat.rootGaussianRatPrecRound (.ofParts (q a) (q b)) n p.toNat! p.toNat! (md m) (md m)
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Exact and rounded roots -/

#guard value "-8 0 3 53 N = 1.0 1.7320508075688772 e l"
#guard value "8 0 3 53 N = 2.0 0.0 e e"
#guard value "0 8 3 53 N = 1.7320508075688772 1.0 l e"
#guard value "-2 2 3 53 N = 1.0 1.0 e e"
#guard value "-16 0 4 53 N = 1.4142135623730951 1.4142135623730951 g g"
#guard value "2 3 5 53 N = 1.2675064916851109 0.252398387219317 l g"
#guard value "2 -3 -5 53 C = 0.7588597559892616 0.15111163516227377 g g"
#guard value "-11 -2 3 53 N = 1.2320508075688772 -1.8660254037844386 l g"
#guard value "1 1 100 53 U = 1.003440799077392 0.0078811676574155 g g"
#guard value "5 7 1 10 N = 5.0 7.0 e e"
#guard value "3 4 -1 53 N = 0.12 -0.16 l l"

/-! ## Enormous exponents -/

#guard value "-8 1@-10000000000000000000000 3 53 N = 1.0 1.7320508075688772 l l"
#guard value "5@10000000000000000000000 3@10000000000000000000000 3 53 N = 2.3867702637274863e1003433318879937317379 4.346642712929489e1003433318879937317378 l g"

/-! ## Special values -/

#guard value "0 0 3 53 N = 0.0 0.0 e e"
#guard value "0 0 -3 53 N = NaN NaN e e"
#guard value "2 3 0 53 N = NaN NaN e e"
#guard value "inf 0 3 53 N = Infinity 0.0 e e"
#guard value "-inf 0 3 53 N = Infinity Infinity e e"
#guard value "1 -inf 3 53 N = Infinity -Infinity e e"
#guard value "nan 1 3 53 N = NaN NaN e e"

/-! ## Gaussian rationals -/

#guard rational "-8/27 0 3 53 N = 0.3333333333333333 0.5773502691896257 l l"
#guard rational "1/3 2/7 3 53 N = 0.7389244685068492 0.17786068767522148 g g"
#guard rational "1/3 2/7 -4 53 F = 1.2092788643022134 -0.21650137196373692 l l"
#guard rational "0 0 5 53 N = 0.0 0.0 e e"
#guard rational "1 1 0 53 N = NaN NaN e e"
