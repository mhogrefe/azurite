/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.PowBase
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `u^z` and `u^z − 1` on `AzComplexFloat`

Signs of zeros, special values, and results at the ends of the exponent range.
The finite values agreed with mpmath, as did 2,100 results for random numbers, precisions and rounding modes (2026-12-28).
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

/-- `O T u a b p p' m m' = x y s t`: `O` is `pow` for `u^z` and `pm1` for `u^z − 1`, with `z = a + bi`, `p` and `p'` bits and the modes `m` and `m'`; `x` and `y`
are the parts and `s` and `t` the comparisons with the exact values (`e`, `l` or `g`).  `T` is `f` for a float and `r` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | [O, T, u, a, b, p, p', m, m'] =>
      let z : AzComplexFloat := if T == "f" then ⟨f a, f b⟩ else AzComplexFloat.nan
      let w : AzGaussianRat := if T == "f" then 0 else .ofParts (q a) (q b)
      let t := match O, T with
        | "pow", "f" => AzComplexFloat.powBasePrecRound (UInt64.ofNat u.toNat!) z p.toNat! p'.toNat! (md m) (md m')
        | "pow", _ => AzComplexFloat.powBaseGaussianRatPrecRound (UInt64.ofNat u.toNat!) w p.toNat! p'.toNat! (md m) (md m')
        | "pm1", "f" => AzComplexFloat.powBaseM1PrecRound (UInt64.ofNat u.toNat!) z p.toNat! p'.toNat! (md m) (md m')
        | "pm1", _ => AzComplexFloat.powBaseM1GaussianRatPrecRound (UInt64.ofNat u.toNat!) w p.toNat! p'.toNat! (md m) (md m')
        | _, _ => (AzComplexFloat.nan, .eq, .eq)
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "pow f 2 3 -0 53 53 N N = 8.0 -0.0 e e"
#guard value "pow f 10 -1@1000000000 1 53 53 N U = -0.0 2.382564904887951e-323228497 g g"
#guard value "pow f 10 1@1000000000 1@-1000000 53 53 N D = Infinity 2.0985787164673875e323228496 g l"
#guard value "pow f 3 1@22 1@-1000000 53 53 N N = 3.865055184227107e2001191 4.2888037150586527e1700161 g l"
#guard value "pow f 2 -inf 3 5 5 N N = -0.0 0.0 e e"
#guard value "pow f 2 -inf nan 5 5 N N = 0.0 0.0 e e"
#guard value "pow f 2 inf -0 5 5 N N = Infinity -0.0 e e"
#guard value "pow f 2 inf 3 5 5 N N = -Infinity Infinity e e"
#guard value "pow f 2 inf inf 5 5 N N = Infinity NaN e e"
#guard value "pow f 2 1 inf 5 5 N N = NaN NaN e e"
#guard value "pow f 1 nan inf 5 5 N N = 1.0 0.0 e e"
#guard value "pow f 0 -1 0 5 5 N N = Infinity -0.0 e e"
#guard value "pow f 0 1 -0 5 5 N N = 0.0 0.0 e e"
#guard value "pow r 3 1@1000000 1 53 53 N N = Infinity Infinity g g"
#guard value "pow r 2 5 0 53 53 N N = 32.0 0.0 e e"
#guard value "pm1 f 2 0 0 53 53 N N = 0.0 0.0 e e"
#guard value "pm1 f 2 -0 -0 53 53 N N = -0.0 -0.0 e e"
#guard value "pm1 f 2 3 -0 53 53 N N = 7.0 -0.0 e e"
#guard value "pm1 f 2 1@-900 1@-1000 53 53 N N = 8.200292872967794e-272 6.468890458846786e-302 l l"
#guard value "pm1 f 10 -1@1000000000 2 53 53 F U = -1.0000000000000002 -2.382564904887951e-323228497 l l"
#guard value "pm1 f 10 1@1000000000 2 53 53 D N = -2.0985787164673875e323228496 -Infinity g l"
#guard value "pm1 f 2 -inf 3 5 5 N N = -1.0 0.0 e e"
#guard value "pm1 f 2 inf 3 5 5 N N = -Infinity Infinity e e"
#guard value "pm1 f 2 inf nan 5 5 N N = Infinity NaN e e"
#guard value "pm1 f 2 1 nan 5 5 N N = NaN NaN e e"
#guard value "pm1 f 1 nan 0 5 5 N N = 0.0 0.0 e e"
#guard value "pm1 f 0 -1 0 5 5 N N = Infinity -0.0 e e"
#guard value "pm1 f 0 2 0 5 5 N N = -1.0 -0.0 e e"
#guard value "pm1 r 0 -1 0 5 5 N N = Infinity 0.0 e e"
#guard value "pm1 r 2 0 0 5 5 N N = 0.0 0.0 e e"
#guard value "pm1 r 10 -1@1000000 1/3 53 53 C D = -0.9999999999999999 0.0 g l"

/-! ## The named functions -/

private def z : AzComplexFloat := ⟨f "1", f "1"⟩
private def w : AzGaussianRat := .ofParts (q "1/3") (q "-1/2")

#guard AzComplexFloat.pow2PrecRound z 53 53 .Nearest .Nearest == AzComplexFloat.powBasePrecRound 2 z 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow2GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexFloat.powBaseGaussianRatPrecRound 2 w 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow2M1PrecRound z 53 53 .Nearest .Nearest == AzComplexFloat.powBaseM1PrecRound 2 z 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow2M1GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexFloat.powBaseM1GaussianRatPrecRound 2 w 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow10PrecRound z 53 53 .Nearest .Nearest == AzComplexFloat.powBasePrecRound 10 z 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow10GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexFloat.powBaseGaussianRatPrecRound 10 w 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow10M1PrecRound z 53 53 .Nearest .Nearest == AzComplexFloat.powBaseM1PrecRound 10 z 53 53 .Nearest .Nearest
#guard AzComplexFloat.pow10M1GaussianRatPrecRound w 53 53 .Nearest .Nearest == AzComplexFloat.powBaseM1GaussianRatPrecRound 10 w 53 53 .Nearest .Nearest
