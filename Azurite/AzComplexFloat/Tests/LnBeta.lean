/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.LnBeta
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the logarithm of the complex Beta function on `AzComplexFloat`

`lnBetaPrecRound`: finite values, the signs of exact zeros, the poles, and `NaN`s and infinities.  Other finite values are tested in
`AzComplexBigExpFloat/Tests/LnBeta.lean`.  Then `lnBetaGaussianRatPrecRound`, `lnBetaFloatGaussianRatPrecRound`, and
`lnAbsBetaPrecRound` and its variants.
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

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

private def out (t : AzComplexFloat.Rounded) : String := s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}"

/-- `f a b c d p p' m m' = x y s t`: the parts of `ln B(a + bi, c + di)` with `p` and `p'` bits and the modes `m` and `m'`, and the
comparisons with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexFloat.lnBetaPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Finite values -/

#guard value "f 1 1 1 1 53 53 N N = -0.23048656838983353 -1.8400756750389453 l l"
#guard value "f -7@-1 -3@-2 5@-1 3 53 53 F C = -0.4605132468578999 17.580171812714116 l g"
#guard value "f 10 10 5@-1 -3 24 113 U D = -10.030791 3.3682684126906933163611639880146793 l l"
#guard value "f 2 0 0 1 53 53 N N = -0.34657359027997264 -2.356194490192345 g g"

/-! ## The signs of zeros -/

#guard value "f 2 0 3 0 20 20 N N = -2.484905 0.0 g e"
#guard value "f 2 -0 3 0 20 20 N N = -2.484905 0.0 g e"
#guard value "f 2 -0 3 -0 20 20 N N = -2.484905 -0.0 g e"
#guard value "f 1 1 1 -1 20 20 N N = -1.301846 0.0 g e"
#guard value "f 1 -1 1 1 20 20 N N = -1.301846 0.0 g e"
#guard value "f 0 1 1 -1 20 20 N N = -1.301846 -1.570797 g l"
#guard value "f -5@-1 3 -5@-1 -3 20 20 N N = -Infinity NaN e e"
#guard value "f 1 -3 -1 3 20 20 N N = -Infinity NaN e e"

/-! ## Poles -/

#guard value "f 0 0 1 1 20 20 N N = NaN NaN e e"
#guard value "f -0 0 1 1 20 20 N N = NaN NaN e e"
#guard value "f 0 0 2 0 20 20 N N = NaN NaN e e"
#guard value "f -0 -0 2 -0 20 20 N N = NaN NaN e e"
#guard value "f -2 0 1 1 20 20 N N = NaN NaN e e"
#guard value "f -2 -0 5@-1 0 20 20 N N = NaN NaN e e"

/-! ## Special values -/

#guard value "f nan 1 1 1 53 53 N N = NaN NaN e e"
#guard value "f 1 1 1 nan 53 53 N N = NaN NaN e e"
#guard value "f inf 0 2 0 53 53 N N = NaN NaN e e"
#guard value "f inf 1 1 1 53 53 N N = NaN NaN e e"
#guard value "f 1 -inf 1 1 53 53 N N = NaN NaN e e"
#guard value "f -inf 0 1 0 53 53 N N = NaN NaN e e"
#guard value "f 1 1 1 1 0 53 N N = NaN NaN e e"

/-- `n` or `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b c d p p' m m' = x y s t`: the parts of `ln B(a + bi, c + di)` for rational `a`, `b`, `c`, `d`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexFloat.lnBetaGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Two Gaussian rationals -/

#guard valueQ "q 1/2 1/2 1/3 -1/4 53 53 N N = 0.7851083894874872 0.13575317892398803 g g"
#guard valueQ "q -5/2 1/1000000 7/3 2 53 53 N N = 1.8812758740451956 -6.1466152009591815 l l"
#guard valueQ "q -7/2 -1/3 22/7 355/113 30 30 U D = 1.885096248 17.07923418 g l"
#guard valueQ "q 100 1/7 1/3 0 53 53 N N = -0.5485246998722684 -0.0004777791965664233 g l"
#guard valueQ "q 3 0 1/2 1/2 53 53 F C = -0.3543256835479553 -1.304544277643971 l g"
#guard valueQ "q 1/3 1/7 5 0 64 64 C F = 0.37802649853838002638 -0.648561651866545726 g l"
#guard valueQ "q 0 1 1 -1 53 53 N N = -1.3018463986037128 -1.5707963267948966 l g"
#guard valueQ "q 1/4 -22/7 1/4 22/7 40 40 N N = -9.17902258164 0.0 g e"
#guard valueQ "q -3/2 1/2 1/2 -1/2 53 53 N N = -Infinity NaN e e"

/-! ## Gaussian rationals on the real axis -/

#guard valueQ "q 1/2 0 1/2 0 53 53 N N = 1.1447298858494002 0.0 l e"
#guard valueQ "q -5/2 0 7/3 0 53 53 F C = -1.794656386345396 -6.283185307179586 l g"
#guard valueQ "q 1/3 0 2/3 0 64 64 N N = 1.2885709220752906379 0.0 g e"
#guard valueQ "q -1/2 0 -1/2 0 53 53 N N = -Infinity NaN e e"

/-! ## Poles of the Gaussian rationals -/

#guard valueQ "q 0 0 1 1 53 53 N N = NaN NaN e e"
#guard valueQ "q -3 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -1 0 2 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 1/3 1/3 0 53 N N = NaN NaN e e"

/-- `m a b c d p p' m m' = x y s t`: the parts of `ln B(a + bi, c + di)` for floats `a`, `b` and rational `c`, `d`. -/
private def valueM (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexFloat.lnBetaFloatGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## A float and a Gaussian rational -/

#guard valueM "m 1 1 1/3 1/7 53 53 N N = 0.9577927704507812 -0.7856190601610255 l g"
#guard valueM "m 5@-1 -3@-2 22/7 0 53 53 F C = -3.157139117942951 0.688610110683416 l g"
#guard valueM "m 2 0 1/3 1/3 53 53 N N = 0.43404431502813867 -1.0303768265243125 l l"
#guard valueM "m 1@-40 1@-40 1/2 1/2 53 53 N N = 27.379313632119416 -0.785398163398494 g g"
#guard valueM "m -3@-1 1 3/2 -1 40 40 U D = -Infinity NaN e e"
#guard valueM "m 5@-1 0 1/2 0 53 53 N N = 0.16390063283767395 0.0 g e"
#guard valueM "m 0 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 -2 0 53 53 N N = NaN NaN e e"
#guard valueM "m inf 0 1/2 0 53 53 N N = NaN NaN e e"
#guard valueM "m nan 1 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 1/2 1/2 53 0 N N = NaN NaN e e"

/-! ## `ln |B|` -/

/-- `a a b c d p m = x s`: `ln |B(a + bi, c + di)|` with `p` bits and the mode `m`. -/
private def valueA (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, m] =>
      let t := AzComplexFloat.lnAbsBetaPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! (md m)
      s!"{id t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueA "a 1 1 1 1 53 N = -0.23048656838983353 l"
#guard valueA "a -7@-1 -3@-2 5@-1 3 53 F = -0.4605132468578999 l"
#guard valueA "a 10 10 5@-1 -3 24 U = -10.030791 l"
#guard valueA "a 2 0 0 1 53 N = -0.34657359027997264 g"
#guard valueA "a 2 0 3 0 20 N = -2.484905 g"
#guard valueA "a 1 1 1 -1 20 N = -1.301846 g"
#guard valueA "a -5@-1 3 -5@-1 -3 20 N = -Infinity e"
#guard valueA "a 0 0 1 1 20 N = NaN e"

/-- `aq a b c d p m = x s`: `ln |B(a + bi, c + di)|` for rational `a`, `b`, `c`, `d`. -/
private def valueAQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, m] =>
      let t := AzComplexFloat.lnAbsBetaGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! (md m)
      s!"{id t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueAQ "aq 1/2 1/2 1/3 -1/4 53 N = 0.7851083894874872 g"
#guard valueAQ "aq -7/2 -1/3 22/7 355/113 30 U = 1.885096248 g"
#guard valueAQ "aq -3/2 1/2 1/2 -1/2 53 N = -Infinity e"
#guard valueAQ "aq 1/2 0 1/2 0 53 N = 1.1447298858494002 l"
#guard valueAQ "aq 0 0 1 1 53 N = NaN e"

/-- `am a b c d p m = x s`: `ln |B(a + bi, c + di)|` for floats `a`, `b` and rational `c`, `d`. -/
private def valueAM (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, m] =>
      let t := AzComplexFloat.lnAbsBetaFloatGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q c) (q d)) p.toNat! (md m)
      s!"{id t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueAM "am 1 1 1/3 1/7 53 N = 0.9577927704507812 l"
#guard valueAM "am 5@-1 -3@-2 22/7 0 53 F = -3.157139117942951 l"
#guard valueAM "am -3@-1 1 3/2 -1 40 U = -Infinity e"
#guard valueAM "am 0 0 1/2 1/2 53 N = NaN e"
#guard valueAM "am inf 0 1/2 0 53 N = NaN e"
