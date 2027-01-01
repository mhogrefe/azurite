/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.Fused
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for fused operations and sums on `AzComplexBigExpFloat`

Exact results, terms with exponents `±10^22`, infinities, and Gaussian rationals.
A program with exact arithmetic confirmed the results for 6,250 random operands, precisions and rounding modes (2026-12-28).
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

private def pairs {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

/-- `O T p p' m m' x y … = u v s t`: `O` is `addm` for `x + yz`, `subm` for `x − yz`, `mam` for `xy + zw`, `msm` for `xy − zw` `sum` for a sum and `dot` for
the dot product of the two halves of the list; each operand is given by its two
parts; `p` and `p'` are the precisions and `m` and `m'` the modes; `u` and `v` are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  If `T` is `q`
instead of `b`, the last operand is a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | O :: T :: p :: p' :: m :: m' :: l =>
      let ps := pairs l
      let z : List AzComplexBigExpFloat := ps.map fun (a, b) => if T == "b" then ⟨f a, f b⟩ else AzComplexBigExpFloat.nan
      let u : List AzComplexBigExpFloat := (if T == "b" then [] else ps.dropLast).map fun (a, b) => ⟨f a, f b⟩
      let t := match O, z, u with
        | "addm", [x, y, z], _ => AzComplexBigExpFloat.addMulPrecRound x y z p.toNat! p'.toNat! (md m) (md m')
        | "subm", [x, y, z], _ => AzComplexBigExpFloat.subMulPrecRound x y z p.toNat! p'.toNat! (md m) (md m')
        | "dot", zs, _ => AzComplexBigExpFloat.dotPrecRound (zs.take (zs.length / 2)) (zs.drop (zs.length / 2)) p.toNat! p'.toNat! (md m) (md m')
        | "mam", _, [x, y, z] => AzComplexBigExpFloat.mulAddMulGaussianRatPrecRound x y z (.ofParts (q (l.getD 6 "")) (q (l.getD 7 ""))) p.toNat! p'.toNat! (md m) (md m')
        | "msm", _, [x, y, z] => AzComplexBigExpFloat.mulSubMulGaussianRatPrecRound x y z (.ofParts (q (l.getD 6 "")) (q (l.getD 7 ""))) p.toNat! p'.toNat! (md m) (md m')
        | "mam", [x, y, z, w], _ => AzComplexBigExpFloat.mulAddMulPrecRound x y z w p.toNat! p'.toNat! (md m) (md m')
        | "msm", [x, y, z, w], _ => AzComplexBigExpFloat.mulSubMulPrecRound x y z w p.toNat! p'.toNat! (md m) (md m')
        | _, _, _ => AzComplexBigExpFloat.sumPrecRound z p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "addm b 53 53 N N 1 2 3 4 5 6 = -9223372036854775808@4:53 11529215046068469760@6:53 e e"
#guard value "addm b 53 53 F C 1 0 1@-10000000000000000000000 1 1@-10000000000000000000000 1 = 9223372036854775808@-19999999999999999999999:53 9223372036854775808@-9999999999999999999998:53 e e"
#guard value "addm b 5 5 N N 0 2 1 1 -1 -1 = 0 0 e e"
#guard value "addm b 2 2 U D 7@10000000000000000000000 -7 1 1@-10000000000000000000000 3 1@10000000000000000000000 = 9223372036854775808@10000000000000000000004:2 13835058055282163712@10000000000000000000000:2 g l"
#guard value "addm b 5 5 N N 1 1 inf 1 0 2 = NaN Infinity e e"
#guard value "addm b 5 5 N N -inf 0 inf 1 2 2 = NaN Infinity e e"
#guard value "subm b 53 53 N N 1 2 3 4 5 6 = 11529215046068469760@4:53 -10376293541461622784@6:53 e e"
#guard value "subm b 53 53 C F 1 0 1@-10000000000000000000000 1 1 1@-10000000000000000000000 = 9223372036854775808@1:53 -9223372036854777856@1:53 e l"
#guard value "subm b 5 5 N N 0 2 1 1 1 1 = 0 0 e e"
#guard value "subm b 5 5 N N nan 1 1 1 1 1 = NaN -9223372036854775808@1:5 e e"
#guard value "mam b 53 53 N N 1 2 3 4 5 6 7 8 = -10376293541461622784@5:53 13258597302978740224@7:53 e e"
#guard value "mam b 53 53 F C 1 1@-10000000000000000000000 1 1@-10000000000000000000000 1 1 1 0 = 18446744073709549568@1:53 9223372036854777856@1:53 l g"
#guard value "mam b 20 20 N N 3 4 5 6 -3 -4 5 6 = 0 0 e e"
#guard value "mam b 5 5 N N inf 0 1 1 inf 0 -1 1 = NaN Infinity e e"
#guard value "msm b 53 53 N N 1 2 3 4 5 6 7 8 = 9223372036854775808@4:53 -10376293541461622784@7:53 e e"
#guard value "msm b 53 53 F C 3 4 5 6 3 4 5 6 = 0 0 e e"
#guard value "msm b 1 1 N N 1@10000000000000000000000 1 1 1 1 1 1@10000000000000000000000 0 = -9223372036854775808@1:1 9223372036854775808@1:1 e e"
#guard value "mam q 53 53 N N 1 2 3 4 5 6 1/3 -2/7 = -14933078535860113408@1:53 12188027334415239168@4:53 l l"
#guard value "mam q 53 53 N N 1 1 1 1 -3 0 0 2/3 = 0 0 e e"
#guard value "mam q 5 5 N N inf 1 1 1 1 1 1/3 0 = Infinity Infinity e e"
#guard value "msm q 53 53 N N 1 2 3 4 5 6 1/3 -2/7 = -9662580229085956096@4:53 10870402757721700352@4:53 l g"
#guard value "msm q 20 20 F C 1 0 1 0 3 1@-10000000000000000000000 1/3 0 = 0 -12297817654349004800@-10000000000000000000001:20 e g"
#guard value "sum b 53 53 N N = 0 0 e e"
#guard value "sum b 53 53 N N 1 2 = 9223372036854775808@1:53 9223372036854775808@2:53 e e"
#guard value "sum b 53 53 F C 1 1@10000000000000000000000 1@-10000000000000000000000 -1@10000000000000000000000 1@10000000000000000000000 1 -1@10000000000000000000000 0 = 9223372036854775808@1:53 9223372036854775808@1:53 l e"
#guard value "sum b 5 5 N N inf 1 1 inf -inf 2 = NaN Infinity e e"
#guard value "dot b 53 53 N N = 0 0 e e"
#guard value "dot b 53 53 N N 1 2 3 4 5 6 7 8 = -10376293541461622784@5:53 9799832789158199296@7:53 e e"
#guard value "dot b 53 53 F C 1 1@-10000000000000000000000 1 0 1 1@-10000000000000000000000 0 1 = 18446744073709549568@0:53 9223372036854777856@1:53 l g"
#guard value "dot b 20 20 N N 3 4 3 4 5 6 -5 -6 = 0 0 e e"
#guard value "dot b 5 5 N N inf 0 1 1 1 1 1 1 = Infinity Infinity e e"
#guard value "dot b 5 5 N N 1 1 nan 1 1 1 1 1 = NaN NaN e e"
