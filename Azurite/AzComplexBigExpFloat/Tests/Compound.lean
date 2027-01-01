/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Compound
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `(1 + z)^n` on `AzComplexBigExpFloat`

Short and long sums `1 + z`, parts with enormous exponents next to numbers with few bits, powers that are too long to be formed, and special
values.  The finite values were checked against exact integer arithmetic or mpmath (2026-12-27).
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

/-- `a b n p m = x y c d`: `(1 + z)^n` with `p` bits and the rounding mode `m` for both parts, and the comparisons with
the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, n, p, m] =>
      let n := AzInt.ofInt n.toInt!
      let t := AzComplexBigExpFloat.compoundPrecRound ⟨f a, f b⟩ n p.toNat! p.toNat! (md m) (md m)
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
      let t := AzComplexBigExpFloat.compoundGaussianRatPrecRound (.ofParts (q a) (q b)) n p.toNat! p.toNat! (md m) (md m)
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Short sums -/

#guard value "0 1 2 53 N = 0.0 2.0 e e"
#guard value "1 2 3 53 N = -16.0 16.0 e e"
#guard value "-3 0 3 53 N = -8.0 0.0 e e"
#guard value "1 1 -3 53 N = 0.016 -0.088 g g"
#guard value "-1 2 5 53 N = 0.0 32.0 e e"
#guard value "0 1 1000000 53 N = 9.950204133230583e150514 0.0 e e"
#guard value "0 1 -1001 53 N = 1.5274681817498023e-151 -1.5274681817498023e-151 e e"
#guard value "2 5 200 53 N = 4.1681697906678085e152 -1.3424781326557022e153 g l"
#guard value "7@-2 9@-2 1000 53 F = 2.6857342488089167e550 3.1342595808316342e550 l l"
#guard value "7@-2 9@-2 -1000 53 C = 1.5764356467514644e-551 -1.8397049267203308e-551 g g"
#guard value "1@-10 1@-10 1000000000000 53 N = 5.1183226294556475e424115435 -1.7378713665832369e424115435 l g"

/-! ## Tiny and huge parts: next to short numbers -/

#guard value "1@-10000000000000000000000 1@-10000000000000000000000 3 53 N = 1.0 1.2251069674239487e-3010299956639811952137 l l"
#guard value "1@-10000000000000000000000 1@-10000000000000000000000 3 53 F = 1.0 1.2251069674239487e-3010299956639811952137 l l"
#guard value "-5@-10000000000000000000000 3 7 53 C = -2456.0 1992.0 g g"
#guard value "9@-10000000000000000000000 -1 -1 10 D = 0.4995 0.4995 l l"
#guard value "1@-10000000000000000000000 1 1000002 53 N = 4.0633629303467274e-3010299956639811801617 1.9900408266461167e150515 l l"
#guard value "1@-10000000000000000000000 -1 -1000002 53 U = 1.026033738633227e-3010299956639812102647 5.025022535267952e-150516 g g"
#guard value "3@10000000000000000000000 3@10000000000000000000000 -30 53 N = -6.49408299945281e-93319298655834170516278 3.180497624517483e-90308998699194358564141 g g"
#guard value "-27@10000000000000000000000 1@-10000000000000000000000 5 53 N = -1.263441230822702e15051499783199059760694 3.9018160941180865e9030899869919435856418 l g"
#guard value "3@-10000000000000000000000 9@-20000000000000000000000 -5 53 N = 1.0 -7.504435408153521e-6020599913279623904274 g l"
#guard value "1@-10000000000000000000000 5@10000000000000000000000 8 53 N = 5.0505420826263814e24082399653118495617104 -3.2999756238365016e21072099696478683664967 g g"
#guard value "1@10000000000000000000000 3@20000000000000000000000 -3 53 N = -7.014642163094666e-21072099696478683664964 1.7177215581047086e-18061799739838871712826 g l"
#guard value "1@-10000000000000000000000 3@-900000000000000000000000 53 100 N = 1.0 1.570887488022251384183974197234e-270926996097583075692363 l l"
#guard value "5@-10000000000000000000000 0 -100 53 F = 0.9999999999999999 0.0 l e"
#guard value "1@-10000000000000000000000 7 1 53 U = 1.0000000000000002 7.0 g e"

/-! ## Powers that are too long -/

#guard value "3@-2500 5@2600 1000000 53 N = 5.378821428282457e783376958 -2.258023178757118e783376181 g g"
#guard value "-3@2500 1@-9000 -1000001 53 N = -3.41363383795246e-753052864 -1.6260952404572745e-753056320 l g"
#guard value "3@2500 -3@2500 -1000002 53 N = 6.746911168631798e-753204880 1.521403930551346e-753204132 g g"
#guard value "1@-303 -5@-11998 118 53 D = 1.0 -1.0303007956164416e-3609 l g"
#guard value "1@-3000 3@-20 1000000 53 N = -0.9609017740344069 0.2769042544695666 l l"
#guard value "3@10000000000000000000000 3@10000000000000000000000 1000002 53 N = 2.309677209185058e3010302966939768591949968727 3.3935082994863963e3010305977239725231761920859 g l"
#guard value "3@-10000000000000000000000 5@10000000000000000000000 1000000 53 N = 1.7752776539417608e3010299956639811952138087917 -1.4499366819707285e3010296946339855312326135785 g g"

/-! ## Special values -/

#guard value "-1 0 2 53 N = 0.0 0.0 e e"
#guard value "-1 0 0 53 N = 1.0 0.0 e e"
#guard value "-1 0 -1 53 N = NaN NaN e e"
#guard value "nan nan 0 53 N = 1.0 0.0 e e"
#guard value "nan 0 1 53 N = NaN NaN e e"
#guard value "inf 0 3 53 N = Infinity 0.0 e e"
#guard value "-inf 0 3 53 N = -Infinity 0.0 e e"
#guard value "inf 0 -2 53 N = 0.0 0.0 e e"
#guard value "5 inf 2 53 N = -Infinity 0.0 e e"
#guard value "-5 inf 1 53 N = 0.0 Infinity e e"
#guard value "5 nan 2 53 N = NaN NaN e e"
#guard value "1 1 2 0 N = NaN NaN e e"

/-! ## Gaussian rationals -/

#guard rational "1/3 2/7 3 53 N = 2.0438397581254724 1.500485908649174 l g"
#guard rational "1/3 2/7 -5 53 C = 0.10453258396881149 -0.18456363607701928 g g"
#guard rational "-1 0 -1 53 N = NaN NaN e e"
#guard rational "-1 0 2 53 N = 0.0 0.0 e e"
#guard rational "-4/3 0 3 53 N = -0.037037037037037035 0.0 g e"
#guard rational "-1/2 1/2 9 53 N = 0.03125 0.03125 e e"

/-! ## Next to a number with few bits, `(1 + z)^n` agrees with the power of the exact sum -/

private def same (a b : String) (n : Int) : Bool :=
  let l := AzComplexBigExpFloat.compoundPrecRound ⟨f a, f b⟩ (AzInt.ofInt n) 20 20 .Nearest .Floor
  let r := AzComplexBigExpFloat.powGaussianIntPrecRound ⟨AzBigExpFloat.exactAdd .one (f a), f b⟩ ⟨AzInt.ofInt n, 0⟩ 20 20 .Nearest .Floor
  s!"{l.1.re} {l.1.im} {tag l.2.1} {tag l.2.2}" == s!"{r.1.re} {r.1.im} {tag r.2.1} {tag r.2.2}"

#guard same "1@-300" "1@-300" 5
#guard same "3@300" "-1@-300" 4
#guard same "-1@-300" "1" 6
#guard same "5@300" "5@300" (-3)
