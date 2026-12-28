/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.Gudermannian
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex Gudermannian function on `AzComplexBigExpFloat`

Real and imaginary numbers, the branch cuts, numbers next to the branch points, large numbers, exponents `±10^22` with values extremely close to
short numbers, special values, and Gaussian rationals.  The values agreed with mpmath, as did 3,000 results for random numbers, precisions and
rounding modes (2026-12-27).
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

/-- `F T a b p p' m m' = x y s t`: the parts of `gd (a + bi)`, or `gd⁻¹ (a + bi)` if `F` is `inv`, with `p` and `p'` bits and the modes `m` and
`m'`, and the comparisons with the exact values (`e`, `l` or `g`); `T` is `b` for a float and `q` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [F, T, a, b, p, p', m, m'] =>
      let t := if T == "b" then
          (if F == "gd" then AzComplexBigExpFloat.gdPrecRound else AzComplexBigExpFloat.gdInvPrecRound) ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
        else (if F == "gd" then AzComplexBigExpFloat.gdGaussianRatPrecRound else AzComplexBigExpFloat.gdInvGaussianRatPrecRound) (.ofParts (q a) (q b)) p.toNat! p'.toNat!
          (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## `gd` -/

#guard value "gd b 1 0 53 53 N N = 15970628084149753856@0:53 0 g e"
#guard value "gd b 1 1 53 53 N N = 10513366184490100736@1:53 11283773647453595648@0:53 l l"
#guard value "gd b 1 2 53 53 N N = 17627018245772701696@1:53 12480204815954302976@0:53 l g"
#guard value "gd b -1 2 53 53 N N = -17627018245772701696@1:53 12480204815954302976@0:53 g g"
#guard value "gd b 1 -2 20 100 F U = 17627000980597899264@1:20 -230219144227386429676784171618301640704@0:100 l l"
#guard value "gd b 0 1 53 53 N N = 0 11309617357365248000@1:53 e g"
#guard value "gd b 0 2 53 53 N N = 14488038916154245120@2:53 14051368667434041344@1:53 l l"
#guard value "gd b 0 -4 53 1 D U = 14488038916154245120@2:53 9223372036854775808@1:1 l g"
#guard value "gd b 0 7 53 53 N N = 0 14526685635692740608@0:53 e l"
#guard value "gd b 0 0 53 53 N N = 0 0 e e"
#guard value "gd b 1@-300 2 53 53 F F = 14488038916154245120@2:53 14051368667434041344@1:53 l l"
#guard value "gd b 1@-300 3 53 53 F C = 14488038916154245120@2:53 10482779835329718272@-2:53 l g"
#guard value "gd b 100 3 100 53 N N = 267257146016241686964920093290453270528@1:100 17277045912874881024@-146:53 l g"
#guard value "gd b 100000 3 100 53 F N = 267257146016241686964920093290453270528@1:100 14684272113614872576@-144271:53 l l"
#guard value "gd b 0 14148475504056880@-53 53 53 N N = 0 10959961025608802304@6:53 e l"
#guard value "gd b 1@-60 14148475504056880@-53 53 53 N N = 16722070730594762752@-6:53 10959932111820685312@6:53 l l"
#guard value "gd b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 F F = 9223372036854775808@-9999999999999999999999:53 18446744073709549568@-10000000000000000000000:53 l l"
#guard value "gd b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 C C = 9223372036854777856@-9999999999999999999999:53 9223372036854775808@-9999999999999999999999:53 g g"
#guard value "gd b 7@-10000000000000000000000 4@-10000000000000000000000 3 3 F F = 13835058055282163712@-9999999999999999999997:3 16140901064495857664@-9999999999999999999998:3 l l"
#guard value "gd b 7@-10000000000000000000000 5@-10000000000000000000000 3 3 F F = 16140901064495857664@-9999999999999999999997:3 9223372036854775808@-9999999999999999999997:3 l l"
#guard value "gd b 1@10000000000000000000000 0 20 20 N N = 14488044816878796800@1:20 0 g e"
#guard value "gd b inf 5 20 20 N N = 14488044816878796800@1:20 0 g e"
#guard value "gd b -inf nan 20 20 N N = -14488044816878796800@1:20 0 l e"
#guard value "gd b nan 0 20 20 N N = NaN 0 e e"
#guard value "gd b nan 1 20 20 N N = NaN NaN e e"
#guard value "gd b 1 inf 20 20 N N = NaN NaN e e"
#guard value "gd q 1/3 0 53 53 N N = 12076220571345643520@-1:53 0 g e"
#guard value "gd q 1/3 -5/7 53 53 N N = 15581789864281950208@-1:53 -13382876793287569408@0:53 g g"
#guard value "gd q -1/3 5/2 53 53 F C = -12639349505823571968@2:53 11854669955990114304@0:53 l g"
#guard value "gd q 0 13/7 53 53 N N = 14488038916154245120@2:53 17864140603147515904@1:53 l l"
#guard value "gd q 1/3@-100 1/7@-100 53 53 N N = 12297829382473033728@-101:53 10540996613548314624@-102:53 l l"
#guard value "gd q 1/4 1/2 53 53 N N = 10340258086417412096@-1:53 9286963988934668288@0:53 g g"
#guard value "gd q 0 0 53 53 N N = 0 0 e e"

/-! ## `gd⁻¹` -/

#guard value "inv b 1 0 53 53 N N = 11309617357365248000@1:53 0 g e"
#guard value "inv b 2 0 53 53 N N = 14051368667434041344@1:53 14488038916154245120@2:53 l l"
#guard value "inv b -2 0 53 53 N N = -14051368667434041344@1:53 14488038916154245120@2:53 g l"
#guard value "inv b 2 -1 53 53 N N = 12480204815954302976@0:53 -17627018245772701696@1:53 g g"
#guard value "inv b 1 1 53 53 N N = 11283773647453595648@0:53 10513366184490100736@1:53 l l"
#guard value "inv b 0 1 53 53 N N = 0 15970628084149753856@0:53 e g"
#guard value "inv b 14148475504056880@-53 0 53 53 N N = 10959961025608802304@6:53 0 l e"
#guard value "inv b 3 1@-300 53 53 N N = 10482779835329718272@-2:53 14488038916154245120@2:53 g l"
#guard value "inv b 3 100 53 53 N N = 17277045912874881024@-146:53 14488038916154245120@1:53 g l"
#guard value "inv b 5@-10000000000000000000000 3@-10000000000000000000000 3 2 F U = 9223372036854775808@-9999999999999999999997:3 9223372036854775808@-9999999999999999999997:2 l g"
#guard value "inv b 5 -inf 20 20 N N = 0 -14488044816878796800@1:20 e l"
#guard value "inv b 0 nan 20 20 N N = 0 NaN e e"
#guard value "inv b inf 1 20 20 N N = NaN NaN e e"
#guard value "inv q 1/3 -5/7 53 53 N N = 9755184842124535808@-1:53 -12689701692861204480@0:53 l g"
#guard value "inv q 9/4 0 53 53 N N = 9596632548552585216@1:53 14488038916154245120@2:53 l l"
#guard value "inv q 9/5 1000/3 53 53 D U = 9637876394588219392@-479:53 14488038916154247168@1:53 l g"
