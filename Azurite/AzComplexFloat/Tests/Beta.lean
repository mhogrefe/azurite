/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Beta
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex Beta function on `AzComplexFloat`

`betaPrecRound`: finite values, the signs of exact zeros (an imaginary zero is `−0` only if both imaginary parts are negative or
`−0`; a real zero is `+0`), the poles (`NaN` at `±0` too), a result beyond the exponent range, and `NaN`s and infinities.  Other
finite values are tested in `AzComplexBigExpFloat/Tests/Beta.lean`.  Then `betaGaussianRatPrecRound` and
`betaFloatGaussianRatPrecRound`.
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

/-- `f a b c d p p' m m' = x y s t`: the parts of `B(a + bi, c + di)` with `p` and `p'` bits and the modes `m` and `m'`, and the
comparisons with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexFloat.betaPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Finite values -/

#guard value "f 1 1 1 1 53 53 N N = -0.211272372936533 -0.7655283165378005 g g"
#guard value "f -7@-1 -3@-2 5@-1 3 53 53 F C = 0.18731241702036588 -0.602514922727243 l g"
#guard value "f 10 10 5@-1 -3 24 113 U D = -0.000042897173 -9.893785502759440470043356801994922e-6 l g"
#guard value "f 2 0 0 1 53 53 N N = -0.5 -0.5 e e"

/-! ## The signs of zeros -/

#guard value "f 2 0 3 0 20 20 N N = 0.0833334 0.0 g e"
#guard value "f 2 -0 3 0 20 20 N N = 0.0833334 0.0 g e"
#guard value "f 2 -0 3 -0 20 20 N N = 0.0833334 -0.0 g e"
#guard value "f 1 1 1 -1 20 20 N N = 0.272029 0.0 l e"
#guard value "f 1 -1 1 1 20 20 N N = 0.272029 0.0 l e"
#guard value "f 0 1 1 -1 20 20 N N = 0.0 -0.272029 e g"
#guard value "f -5@-1 3 -5@-1 -3 20 20 N N = 0.0 0.0 e e"
#guard value "f 1 -3 -1 3 20 20 N N = 0.0 0.0 e e"

/-! ## Poles -/

#guard value "f 0 0 1 1 20 20 N N = NaN NaN e e"
#guard value "f -0 0 1 1 20 20 N N = NaN NaN e e"
#guard value "f 0 0 2 0 20 20 N N = NaN NaN e e"
#guard value "f -0 -0 2 -0 20 20 N N = NaN NaN e e"
#guard value "f -2 0 1 1 20 20 N N = NaN NaN e e"
#guard value "f -2 -0 5@-1 0 20 20 N N = NaN NaN e e"

/-! ## The exponent range -/

#guard value "f 1@-1073741824 1@-1073741824 1@-1073741824 -3@-1073741824 53 53 N N = Infinity -8.394314865869551e323228495 g l"
#guard value "f 1@-1073741824 1@-1073741824 1@-1073741824 -3@-1073741824 53 53 U D = Infinity -8.39431486586955e323228495 g g"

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

/-- `q a b c d p p' m m' = x y s t`: the parts of `B(a + bi, c + di)` for rational `a`, `b`, `c`, `d`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexFloat.betaGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Two Gaussian rationals -/

#guard valueQ "q 1/2 1/2 1/3 -1/4 53 53 N N = 2.1724715546829985 0.2967450607588786 l g"
#guard valueQ "q -5/2 1/1000000 7/3 2 53 53 N N = 6.500772672575083 0.8933723461330615 g g"
#guard valueQ "q -7/2 -1/3 22/7 355/113 30 30 U D = -1.305568509 -6.45630753 l g"
#guard valueQ "q 100 1/7 1/3 0 53 53 N N = 0.577801546738724 -0.0002760615797814626 l l"
#guard valueQ "q 3 0 1/2 1/2 53 53 F C = 0.1846153846153846 -0.6769230769230768 l g"
#guard valueQ "q 1/3 1/7 5 0 64 64 C F = 1.1630751420226576189 -0.88153802302783905985 g l"
#guard valueQ "q 0 1 1 -1 53 53 N N = 0.0 -0.27202905498213314 e g"
#guard valueQ "q 1/4 -22/7 1/4 22/7 40 40 N N = 0.0001031813352104 0.0 g e"
#guard valueQ "q -3/2 1/2 1/2 -1/2 53 53 N N = 0.0 0.0 e e"

/-! ## Gaussian rationals on the real axis -/

#guard valueQ "q 1/2 0 1/2 0 53 53 N N = 3.141592653589793 0.0 l e"
#guard valueQ "q -5/2 0 7/3 0 53 53 F C = 0.16618454581635012 0.0 l e"
#guard valueQ "q 1/3 0 2/3 0 64 64 N N = 3.6275987284684357013 0.0 g e"
#guard valueQ "q -1/2 0 -1/2 0 53 53 N N = 0.0 0.0 e e"

/-! ## Poles of the Gaussian rationals -/

#guard valueQ "q 0 0 1 1 53 53 N N = NaN NaN e e"
#guard valueQ "q -3 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -1 0 2 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 1/3 1/3 0 53 N N = NaN NaN e e"

/-- `m a b c d p p' m m' = x y s t`: the parts of `B(a + bi, c + di)` for floats `a`, `b` and rational `c`, `d`. -/
private def valueM (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexFloat.betaFloatGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## A float and a Gaussian rational -/

#guard valueM "m 1 1 1/3 1/7 53 53 N N = 1.8422694983660823 -1.843083580947183 l g"
#guard valueM "m 5@-1 -3@-2 22/7 0 53 53 F C = 0.032852038360493455 0.027037297461643954 l g"
#guard valueM "m 2 0 1/3 1/3 53 53 N N = 0.7941176470588235 -1.3235294117647058 l g"
#guard valueM "m 1@-40 1@-40 1/2 1/2 53 53 N N = 549755813888.2909 -549755813889.4407 g l"
#guard valueM "m -3@-1 1 3/2 -1 40 40 U D = 0.0 0.0 e e"
#guard valueM "m 5@-1 0 1/2 0 53 53 N N = 1.1780972450961724 0.0 l e"
#guard valueM "m 0 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 -2 0 53 53 N N = NaN NaN e e"
#guard valueM "m inf 0 1/2 0 53 53 N N = NaN NaN e e"
#guard valueM "m nan 1 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 1/2 1/2 53 0 N N = NaN NaN e e"
