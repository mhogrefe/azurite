/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.ReciprocalGamma
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the reciprocal of the complex gamma function on `AzComplexFloat`

Combinations of `±0`, some finite numbers, `±∞` and `NaN`; the sign of the imaginary zero along the real axis, which changes at the
extrema of `Γ` and from one zero `−n` to the next; and results that overflow or underflow.  Other finite values are tested in
`AzComplexBigExpFloat/Tests/ReciprocalGamma.lean`.  The last section has Gaussian rational arguments
(`reciprocalGammaGaussianRatPrecRound`), with the real axis, the zeros, an overflow and an underflow.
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

/-- `f a b p p' m m' = x y c d`: the parts of `1/Γ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.reciprocalGammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Zeros, infinities and `NaN` -/

#guard value "f 0 0 20 20 N N = 0.0 0.0 e e"
#guard value "f 0 -0 20 20 N N = 0.0 -0.0 e e"
#guard value "f -0 0 20 20 N N = -0.0 0.0 e e"
#guard value "f -0 -0 20 20 N N = -0.0 -0.0 e e"
#guard value "f 0 1 20 20 N N = -0.569608 1.830744 l l"
#guard value "f -0 1 20 20 N N = -0.569608 1.830744 l l"
#guard value "f 0 -2 20 20 N N = 1.687887 -12.94615 l l"
#guard value "f 0 inf 20 20 N N = NaN NaN e e"
#guard value "f -0 -inf 20 20 N N = NaN NaN e e"
#guard value "f 1 inf 20 20 N N = NaN NaN e e"
#guard value "f 1 -inf 20 20 N N = NaN NaN e e"
#guard value "f inf 0 20 20 N N = 0.0 -0.0 e e"
#guard value "f inf -0 20 20 N N = 0.0 0.0 e e"
#guard value "f inf 1 20 20 N N = 0.0 0.0 e e"
#guard value "f inf -1 20 20 N N = 0.0 -0.0 e e"
#guard value "f inf inf 20 20 N N = NaN NaN e e"
#guard value "f inf -inf 20 20 N N = NaN NaN e e"
#guard value "f -inf 0 20 20 N N = NaN NaN e e"
#guard value "f -inf -0 20 20 N N = NaN NaN e e"
#guard value "f -inf 1 20 20 N N = NaN NaN e e"
#guard value "f -inf inf 20 20 N N = NaN NaN e e"
#guard value "f nan 0 20 20 N N = NaN NaN e e"
#guard value "f nan 1 20 20 N N = NaN NaN e e"
#guard value "f 0 nan 20 20 N N = NaN NaN e e"
#guard value "f 1 nan 20 20 N N = NaN NaN e e"
#guard value "f inf nan 20 20 N N = NaN NaN e e"
#guard value "f nan nan 20 20 N N = NaN NaN e e"

/-! ## The real axis: the sign of the imaginary zero -/

#guard value "f 1 0 20 20 N N = 1.0 0.0 e e"
#guard value "f 1 -0 20 20 N N = 1.0 -0.0 e e"
#guard value "f 2 0 20 20 N N = 1.0 -0.0 e e"
#guard value "f 2 -0 20 20 N N = 1.0 0.0 e e"
#guard value "f 3@-1 0 20 20 N N = 1.12838 -0.0 g e"
#guard value "f 5@-2 0 20 20 N N = 1.103262 0.0 l e"
#guard value "f 1@-1 0 20 20 N N = 0.56419 0.0 g e"
#guard value "f 10 0 20 20 N N = 2.755733e-6 -0.0 g e"
#guard value "f -1@-1 0 20 20 N N = -0.282095 0.0 l e"
#guard value "f -1@-1 -0 20 20 N N = -0.282095 -0.0 l e"
#guard value "f -3@-1 0 20 20 N N = 0.423142 -0.0 l e"
#guard value "f -5@-1 0 20 20 N N = -1.057856 0.0 l e"
#guard value "f -1 0 20 20 N N = 0.0 -0.0 e e"
#guard value "f -1 -0 20 20 N N = 0.0 0.0 e e"
#guard value "f -2 0 20 20 N N = 0.0 0.0 e e"
#guard value "f -2 -0 20 20 N N = 0.0 -0.0 e e"
#guard value "f -3 0 20 20 N N = 0.0 -0.0 e e"
#guard value "f -100 0 20 20 N N = 0.0 0.0 e e"
#guard value "f -101 -0 20 20 N N = 0.0 0.0 e e"

/-! ## Finite values -/

#guard value "f 1 1 53 53 N N = 1.8307443965905248 0.5696076410366818 g g"
#guard value "f -1 1 53 53 N N = -1.2611367555538429 -2.4003520376272065 g l"
#guard value "f 3@-2 -5@-1 53 53 N N = 15.840382509852864 3.0070534552275645 g l"
#guard value "f -7@-1 3@-2 53 53 F C = 9.211649911935217 -15.90873633235371 l g"
#guard value "f 10 10 24 113 U D = 0.00009991983 0.0002453400583186280838449626213878472 g l"
#guard value "f 1 1@-100 53 53 N N = 1.0 4.553428719219714e-31 l g"
#guard value "f -1 1@-100 53 53 N N = -2.6309933765581255e-61 -7.888609052210118e-31 g g"
#guard value "f -1 -1@-100 53 53 N N = -2.6309933765581255e-61 7.888609052210118e-31 g l"
#guard value "f 1@-100 1@-100 53 53 N N = 7.888609052210118e-31 7.888609052210118e-31 l l"
#guard value "f 0 1@-100 53 53 N N = -3.592021901303016e-61 7.888609052210118e-31 l l"
#guard value "f -0 1@-100 53 53 N N = -3.592021901303016e-61 7.888609052210118e-31 l l"
#guard value "f -0 -1@-100 53 53 F C = -3.592021901303016e-61 -7.888609052210118e-31 l g"

/-! ## Overflow and underflow -/

#guard value "f -1000 1@-1 53 53 N N = -9.061881748367887e2566 -2.804452049320119e2567 g l"
#guard value "f -100000000 1 53 53 N N = -Infinity Infinity l g"
#guard value "f -100000000 -1 53 53 F C = -Infinity -2.0985787164673875e323228496 l g"
#guard value "f 100000000 1 53 53 N N = 0.0 0.0 l l"
#guard value "f 100000000 -1 53 53 C F = 2.382564904887951e-323228497 -2.382564904887951e-323228497 g l"
#guard value "f 1000000000000 1 53 53 U D = -2.382564904887951e-323228497 -0.0 l g"
#guard value "f 1@-1073741820 1@-1073741820 53 53 N N = 3.812103847820722e-323228496 3.812103847820722e-323228496 l l"
#guard value "f 1@-1073741823 1@-1073741823 53 53 N N = 4.765129809775902e-323228497 4.765129809775902e-323228497 l l"
#guard value "f 0 1@-1073741823 53 53 F F = -2.382564904887951e-323228497 4.765129809775902e-323228497 l l"

/-! ## The precision `0` -/

#guard value "f 1 1 0 20 N N = NaN NaN e e"
#guard value "f 1 1 20 0 N N = NaN NaN e e"
#guard value "f 0 0 0 0 N N = NaN NaN e e"

/-! ## Gaussian rationals -/

/-- `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b p p' m m' = x y c d`: the parts of `1/Γ(a + bi)` for rational `a` and `b`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.reciprocalGammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard valueQ "q 1/2 1/2 20 20 N N = 0.653464 0.609656 l g"
#guard valueQ "q -5/2 1/1000000 20 20 N N = -1.057856 1.16698e-6 l l"
#guard valueQ "q 3 1/1000000000 20 20 F C = 0.4999995 -4.61392e-10 l g"
#guard valueQ "q -7/2 -1/3 20 20 U D = 5.2277 2.611813 g l"
#guard valueQ "q 0 1 20 20 N N = -0.569608 1.830744 l l"
#guard valueQ "q 1/3 1/7 20 20 N N = 0.374438 0.168658 g l"
#guard valueQ "q 100/3 -5/7 20 20 D U = -9.55515e-37 7.228056e-37 g g"
#guard valueQ "q -100/3 5/7 20 20 N N = -4.174165e37 -4.706467e36 l l"
#guard valueQ "q 5 0 20 20 N N = 0.0416667 0.0 g e"
#guard valueQ "q 1/2 0 20 20 N N = 0.56419 0.0 g e"
#guard valueQ "q -5/2 0 20 20 F C = -1.057856 0.0 l e"
#guard valueQ "q 0 0 20 20 N N = 0.0 0.0 e e"
#guard valueQ "q -2 0 20 20 N N = 0.0 0.0 e e"
#guard valueQ "q 1 1 0 5 N N = NaN NaN e e"
#guard valueQ "q 2 300000000 20 20 N N = 9.12423e204656439 7.0923e204656438 g l"
#guard valueQ "q -200000000 1/2 20 20 N N = -Infinity -Infinity l l"
#guard valueQ "q 200000000 1/2 20 20 N N = -0.0 0.0 g l"
