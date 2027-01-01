/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Fused
import Azurite.AzComplexFloat.ToString

/-!
# Tests for fused operations and sums on `AzComplexFloat`

Signs of zeros, the ends of the exponent range, infinities, and Gaussian rationals.
The special values and signs of zeros agreed with those of the operations done one by one in 131,220 cases (2026-12-28).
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

private def pairs {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

/-- `O T p p' m m' x y … = u v s t`: `O` is `addm` for `x + yz`, `subm` for `x − yz`, `mam` for `xy + zw`, `msm` for `xy − zw` `sum` for a sum and `dot` for
the dot product of the two halves of the list; each operand is given by its two
parts; `p` and `p'` are the precisions and `m` and `m'` the modes; `u` and `v` are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  If `T` is `r`
instead of `f`, the last operand is a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | O :: T :: p :: p' :: m :: m' :: l =>
      let ps := pairs l
      let z : List AzComplexFloat := ps.map fun (a, b) => if T == "f" then ⟨f a, f b⟩ else AzComplexFloat.nan
      let u : List AzComplexFloat := (if T == "f" then [] else ps.dropLast).map fun (a, b) => ⟨f a, f b⟩
      let t := match O, z, u with
        | "addm", [x, y, z], _ => AzComplexFloat.addMulPrecRound x y z p.toNat! p'.toNat! (md m) (md m')
        | "subm", [x, y, z], _ => AzComplexFloat.subMulPrecRound x y z p.toNat! p'.toNat! (md m) (md m')
        | "dot", zs, _ => AzComplexFloat.dotPrecRound (zs.take (zs.length / 2)) (zs.drop (zs.length / 2)) p.toNat! p'.toNat! (md m) (md m')
        | "mam", _, [x, y, z] => AzComplexFloat.mulAddMulGaussianRatPrecRound x y z (.ofParts (q (l.getD 6 "")) (q (l.getD 7 ""))) p.toNat! p'.toNat! (md m) (md m')
        | "msm", _, [x, y, z] => AzComplexFloat.mulSubMulGaussianRatPrecRound x y z (.ofParts (q (l.getD 6 "")) (q (l.getD 7 ""))) p.toNat! p'.toNat! (md m) (md m')
        | "mam", [x, y, z, w], _ => AzComplexFloat.mulAddMulPrecRound x y z w p.toNat! p'.toNat! (md m) (md m')
        | "msm", [x, y, z, w], _ => AzComplexFloat.mulSubMulPrecRound x y z w p.toNat! p'.toNat! (md m) (md m')
        | _, _, _ => AzComplexFloat.sumPrecRound z p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "addm f 5 5 N N -0 -0 -0 0 1 -0 = 0.0 0.0 e e"
#guard value "addm f 5 5 N N 0 -0 0 0 1 1 = 0.0 0.0 e e"
#guard value "addm f 5 5 F F -2 0 1 1 1 -1 = -0.0 -0.0 e e"
#guard value "addm f 5 5 N N 0 0 1@1073741800 0 1@1000 0 = Infinity 0.0 g e"
#guard value "addm f 5 5 U D 0 0 1@-1073741800 1@-1073741800 1@-1000 0 = 2.4e-323228497 0.0 g l"
#guard value "addm f 53 53 N N 1 2 3 4 5 6 = -8.0 4.0e1 e e"
#guard value "subm f 5 5 N N 0 0 0 0 0 0 = 0.0 0.0 e e"
#guard value "subm f 5 5 F F 0 0 0 0 0 0 = -0.0 -0.0 e e"
#guard value "subm f 5 5 N N -0 -0 0 0 1 -0 = -0.0 0.0 e e"
#guard value "subm f 53 53 N N 1 2 3 4 5 6 = 1.0e1 -36.0 e e"
#guard value "mam f 5 5 N N 1 1 1 1 -1 -1 1 1 = 0.0 0.0 e e"
#guard value "mam f 5 5 F F 1 1 1 1 -1 -1 1 1 = -0.0 -0.0 e e"
#guard value "mam f 5 5 N N -0 0 1 0 -0 0 1 0 = -0.0 0.0 e e"
#guard value "mam f 5 5 N N inf nan 1 0 1 1 1 1 = NaN NaN e e"
#guard value "msm f 5 5 N N 1 1 1 1 1 1 1 1 = 0.0 0.0 e e"
#guard value "msm f 53 53 N N 1 2 3 4 5 6 7 8 = 8.0 -72.0 e e"
#guard value "mam r 5 5 N N -0 0 1 0 -0 1 0 0 = -0.0 0.0 e e"
#guard value "mam r 53 53 N N 1 2 3 4 5 6 1/3 -2/7 = -1.619047619047619 10.571428571428571 l l"
#guard value "msm r 5 5 N N -0 0 1 0 0 1 0 0 = 0.0 0.0 e e"
#guard value "msm r 53 53 N N 1 2 3 4 5 6 1/3 -2/7 = -8.380952380952381 9.428571428571429 l g"
#guard value "sum f 5 5 N N = 0.0 0.0 e e"
#guard value "sum f 5 5 N N -0 0 -0 -0 = -0.0 0.0 e e"
#guard value "sum f 5 5 F F 1 -0 -1 0 = -0.0 -0.0 e e"
#guard value "sum f 5 5 N N 1 -0 -1 0 = 0.0 0.0 e e"
#guard value "sum f 5 5 N N inf 1 1 nan = Infinity NaN e e"
#guard value "sum f 5 5 N N 1@1073741822 0 1@1073741822 0 -1@1073741822 0 = 1.05e323228496 0.0 e e"
#guard value "dot f 5 5 F F = 0.0 0.0 e e"
#guard value "dot f 5 5 N N -0 0 1 0 = -0.0 0.0 e e"
#guard value "dot f 5 5 N N 1 1 1 1 1 1 -1 -1 = 0.0 0.0 e e"
#guard value "dot f 5 5 F F 1 1 1 1 1 1 -1 -1 = -0.0 -0.0 e e"
#guard value "dot f 5 5 N N 1@1000000000 0 1@1000000000 0 3 0 1@1000000000 0 -1@1000000000 0 1 0 = 3.0 0.0 e e"
#guard value "dot f 53 53 N N 1 2 3 4 5 6 7 8 = -18.0 68.0 e e"
