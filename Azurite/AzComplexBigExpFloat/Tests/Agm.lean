/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.Agm
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex AGM on `AzComplexBigExpFloat`

Values on the branch cut `w/z < 0` and next to it, zero parts, `w/z > 0`, nearly equal and nearly real numbers, exponents `±10^22`, special
values, and Gaussian rationals.  They agreed with an iteration in mpmath with the same choice of the roots, as did 2,100 results for random
numbers, precisions and rounding modes (2026-12-27).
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

/-- `T a b c d p p' m m' = x y s t`: the parts of `AGM(a + bi, c + di)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`); `T` is `b` for floats and `q` for Gaussian rationals. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [T, a, b, c, d, p, p', m, m'] =>
      let t := if T == "b" then AzComplexBigExpFloat.agmPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! p'.toNat! (md m) (md m')
        else AzComplexBigExpFloat.agmGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Floats -/

#guard value "b 1 0 0 1 53 53 N N = 11050893137290878976@0:53 11050893137290878976@0:53 g g"
#guard value "b 1 0 -2 0 53 53 N N = -15604698796688922624@-1:53 -12198208050918580224@0:53 g l"
#guard value "b -2 0 1 0 53 53 N N = -15604698796688922624@-1:53 -12198208050918580224@0:53 g l"
#guard value "b 1 0 -2 1@-200 53 53 N N = -15604698796688922624@-1:53 12198208050918580224@0:53 g g"
#guard value "b 1 0 -2 -1@-200 53 53 N N = -15604698796688922624@-1:53 -12198208050918580224@0:53 g l"
#guard value "b 1 0 0 2 100 1 F U = 252709482399563342618502314811281375232@0:100 9223372036854775808@2:1 l g"
#guard value "b 1 2 3 4 53 53 N N = 17316586985610577920@1:53 13475109236788178944@2:53 g g"
#guard value "b 3 4 1 2 53 53 N N = 17316586985610577920@1:53 13475109236788178944@2:53 g g"
#guard value "b 1 2 3 -4 20 53 C D = 12343011980297109504@2:20 -15815199068503515136@-1:53 g g"
#guard value "b 1 2 -3 -5 53 20 F U = -10555487033757511680@2:53 -16809685609160376320@-2:20 l l"
#guard value "b 1 2 1 -2 53 53 N N = 14352367280123136000@1:53 0 g e"
#guard value "b 1 2 -1 2 53 53 N N = 0 9760116662689687552@2:53 e g"
#guard value "b 1 2 -1 -2 53 53 N N = 0 0 e e"
#guard value "b 0 0 3 4 53 53 N N = 0 0 e e"
#guard value "b 3 4 3 4 53 53 N N = 13835058055282163712@2:53 9223372036854775808@3:53 e e"
#guard value "b 1 2 2 4 53 53 N N = 13436525659298877440@1:53 13436525659298877440@2:53 l l"
#guard value "b -1 2 -3 6 53 53 F F = -17188830925994227712@1:53 17188830925994225664@2:53 l l"
#guard value "b 1 0 2 0 53 53 N N = 13436525659298877440@1:53 0 l e"
#guard value "b 0 -1 0 -3 53 53 N N = 0 -17188830925994225664@1:53 e g"
#guard value "b 1 1 1048577@-20 1048575@-20 53 53 N N = 9223376434901811200@1:53 18446735277617577984@0:53 g l"
#guard value "b 1 1@-300 3 0 53 53 N N = 17188830925994225664@1:53 12737260721692827648@-300:53 l g"
#guard value "b 1@10000000000000000000000 1 3 -1@-10000000000000000000000 20 20 N N = 9870606153614884864@9999999999999999999929:20 9870606153614884864@-71:20 l l"
#guard value "b 1@-10000000000000000000000 5@-60 1@-10000000000000000000000 -5@-60 53 20 D C = 12338257894392621056@-129:53 0 l e"
#guard value "b inf 0 3 0 10 10 N N = Infinity 0 e e"
#guard value "b 0 -inf 0 -inf 10 10 N N = 0 -Infinity e e"
#guard value "b inf 0 0 0 10 10 N N = NaN NaN e e"
#guard value "b inf 1 3 0 10 10 N N = NaN NaN e e"
#guard value "b nan 0 3 0 10 10 N N = NaN NaN e e"

/-! ## Gaussian rationals -/

#guard value "q 1/3 1/2 2/7 -1/5 53 53 N N = 13956162326946762752@-1:53 17831457661136289792@-3:53 g g"
#guard value "q 1/3 0 -2/3 0 53 53 N N = -10403132531125948416@-2:53 -16264277401224773632@-2:53 g l"
#guard value "q 1/3 1/2 1/3 1/2 53 53 N N = 12297829382473033728@-1:53 9223372036854775808@0:53 l e"
#guard value "q 1/3 1/2 2/3 1 53 53 F C = 17915367545731835904@-1:53 13436525659298879488@0:53 l g"
#guard value "q 1/3 1/2 1/3 -1/2 53 53 N N = 16871075580985188352@-1:53 0 g e"
#guard value "q -5/7 2/3 5/7 2/3 53 53 N N = 0 15024023338574925824@0:53 e l"
#guard value "q 0 0 1/3 1 53 53 N N = 0 0 e e"
#guard value "q 1/3 1/7 -1/3 -1/7 53 53 N N = 0 0 e e"
